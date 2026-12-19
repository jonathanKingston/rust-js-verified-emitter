//! Optional typed dataflow passes before the reference, JS and binary
//! paths split. No bytecode or encoded register conventions here.
use super::*;
use std::collections::VecDeque;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Expr {
    Copy(Slot),
    Read(bool, Slot),
    Cast(c::Type, c::UInt, Slot),
    Compare(c::Type, c::Comparison, Slot, Slot),
    Binary(c::UInt, c::Arithmetic, c::Overflow, Slot, Slot),
    Not(Slot),
}
impl Expr {
    fn uses(self, d: Slot) -> bool {
        match self {
            Self::Copy(x) | Self::Read(_, x) | Self::Cast(_, _, x) | Self::Not(x) => d == x,
            Self::Compare(_, _, x, y) | Self::Binary(_, _, _, x, y) => d == x || d == y,
        }
    }
    fn from_step(op: &Step, reuse: bool) -> Option<(Slot, Self)> {
        use c::Operation as O;
        match op {
            Step::Copy(d, x) => Some((*d, Self::Copy(*x))),
            Step::Read { dst, index, table } if reuse => Some((*dst, Self::Read(*table, *index))),
            Step::Scalar { dst, kernel, args } if reuse => {
                let ir = kernel.ir();
                // The validator requires a single kernel instruction with
                // its parameters in order and its result returned directly.
                let e = match ir.blocks[0].instructions[0].operation {
                    O::Cast { target, .. } => Self::Cast(ir.parameters[0], target, args[0]),
                    O::Compare { ty, op, .. } => Self::Compare(ty, op, args[0], args[1]),
                    O::Binary {
                        ty, op, overflow, ..
                    } => Self::Binary(ty, op, overflow, args[0], args[1]),
                    O::Not(_) => Self::Not(args[0]),
                    _ => return None,
                };
                Some((*dst, e))
            }
            _ => None,
        }
    }
}

// On entry to each step, holder = expression must hold for every
// incoming path. A read or checked scalar reaches its successor only
// after it succeeded. The input slice and static table are immutable.
type Facts = BTreeMap<Slot, Expr>;
fn available(f: &Function, reuse: bool) -> Vec<Option<Facts>> {
    let mut incoming = vec![None; f.body.len()];
    incoming[0] = Some(Facts::new());
    let mut todo = VecDeque::from([0]);
    while let Some(i) = todo.pop_front() {
        let mut facts = incoming[i].clone().unwrap();
        let flow = &f.flow[i];
        for &d in &flow.writes {
            facts.retain(|&k, e| d != k && !e.uses(d));
        }
        if let Some((d, e)) = Expr::from_step(&f.body[i], reuse)
            && !e.uses(d)
        {
            facts.insert(d, e);
        }
        for &next in &flow.successors {
            if let Some(prev) = &mut incoming[next] {
                let before = prev.len();
                prev.retain(|k, e| facts.get(k) == Some(e));
                if prev.len() == before {
                    continue;
                }
            } else {
                incoming[next] = Some(facts.clone());
            }
            todo.push_back(next);
        }
    }
    incoming
}

#[derive(Default, Debug)]
struct Stats {
    forwarded: usize,
    removed: usize,
    redirected: usize,
    reads: usize,
    scalars: usize,
}

pub(super) fn rewrite_inputs(op: &mut Step, mut rewrite: impl FnMut(&mut Slot)) {
    match op {
        Step::Copy(_, x) | Step::Read { index: x, .. } => rewrite(x),
        Step::Scalar { args, .. } | Step::Call { args, .. } => args.iter_mut().for_each(rewrite),
        Step::IfEqual(x, y, _) => {
            rewrite(x);
            rewrite(y);
        }
        // Return reads the fixed fields from the signature.
        _ => {}
    }
}

fn propagate(f: &mut Function, stats: &mut Stats) {
    let incoming = available(f, false);
    for (op, facts) in f.body.iter_mut().zip(incoming) {
        let Some(facts) = facts else { continue };
        let rewrite = |s: &mut Slot| {
            // Every link goes to a slot last written strictly earlier.
            let mut x = *s;
            while let Some(Expr::Copy(y)) = facts.get(&x) {
                x = *y;
            }
            stats.forwarded += usize::from(x != *s);
            *s = x;
        };
        rewrite_inputs(op, rewrite);
    }
}

fn reuse(f: &mut Function, stats: &mut Stats) {
    let incoming = available(f, true);
    for (op, facts) in f.body.iter_mut().zip(incoming) {
        if let Some(facts) = facts
            && let Some((d, e)) = Expr::from_step(op, true)
            && !matches!(e, Expr::Copy(_))
            && let Some((&s, _)) = facts.iter().find(|(_, v)| **v == e)
        {
            match e {
                Expr::Read(..) => stats.reads += 1,
                _ => stats.scalars += 1,
            }
            *op = Step::Copy(d, s);
        }
    }
}

// Compute liveness backwards, including repeated loop visits. A dead
// copy generates no demand on its input. All other operations remain
// live for effects, including checked additions and unused reads.
fn dead(op: &Step, live: &BTreeSet<Slot>) -> bool {
    matches!(op, Step::Copy(d,x) if d == x || !live.contains(d))
}
pub(super) fn live_after(f: &Function, remove_dead: bool) -> Vec<BTreeSet<Slot>> {
    let mut predecessors = vec![vec![]; f.body.len()];
    for (i, flow) in f.flow.iter().enumerate() {
        for &next in &flow.successors {
            predecessors[next].push(i);
        }
    }
    let mut after = vec![BTreeSet::new(); f.body.len()];
    let mut todo: VecDeque<_> = (0..f.body.len()).rev().collect();
    while let Some(i) = todo.pop_front() {
        let mut before = after[i].clone();
        if !remove_dead || !dead(&f.body[i], &before) {
            let flow = &f.flow[i];
            for d in &flow.writes {
                before.remove(d);
            }
            before.extend(&flow.reads);
        }
        for &p in &predecessors[i] {
            let n = after[p].len();
            after[p].extend(&before);
            if after[p].len() != n {
                todo.push_back(p);
            }
        }
    }
    after
}

// Retarget an operation directly to the following copy destination.
// No branch can enter between these two operations. The former
// destination must be dead on *every* path following the copy.
fn redirect(f: &mut Function, stats: &mut Stats) {
    let after = live_after(f, false);
    let mut body = Vec::with_capacity(f.body.len());
    for (i, op) in std::mem::take(&mut f.body).into_iter().enumerate() {
        if let Step::Copy(d, s) = op
            && let Some(Step::Read { dst, .. } | Step::Scalar { dst, .. }) = body.last_mut()
            && *dst == s
            && !after[i].contains(&s)
        {
            *dst = d;
            stats.redirected += 1;
        } else {
            body.push(op);
        }
    }
    f.body = body;
}

// A copy whose first consumer is also its last can pass the original
// value directly. Stay inside one basic block and retain the snapshot
// if either slot is overwritten before consumption.
fn local(f: &mut Function, stats: &mut Stats) {
    let after = live_after(f, false);
    let mut omit = BTreeSet::new();
    for i in 0..f.body.len() {
        let Step::Copy(d, x) = f.body[i] else {
            continue;
        };
        for (j, live) in after.iter().enumerate().skip(i + 1) {
            if matches!(f.body[j], Step::Label(_) | Step::Return) {
                break;
            }
            let flow = &f.flow[j];
            if flow.reads.contains(&d) {
                if !live.contains(&d) && flow.reads.iter().filter(|&&s| s == d).count() == 1 {
                    rewrite_inputs(&mut f.body[j], |s| {
                        if *s == d {
                            *s = x;
                        }
                    });
                    omit.insert(i);
                }
                break;
            }
            if flow.writes.contains(&d)
                || flow.writes.contains(&x)
                || flow.successors.as_slice() != [j + 1]
            {
                break;
            }
        }
    }
    stats.forwarded += omit.len();
    stats.removed += omit.len();
    let mut index = 0..;
    f.body.retain(|_| !omit.contains(&index.next().unwrap()));
}

fn eliminate(f: &mut Function, stats: &mut Stats) {
    let after = live_after(f, true);
    let mut iter = after.iter();
    f.body.retain(|op| {
        let remove = dead(op, iter.next().unwrap());
        stats.removed += usize::from(remove);
        !remove
    });
}

impl Module {
    fn pass(
        mut self,
        pool: &BTreeMap<u32, Slot>,
        stats: &mut Stats,
        mut run: impl FnMut(&mut Function, &mut Stats),
    ) -> Result<Self> {
        let mut draft = Draft::default();
        for f in &mut self.functions {
            run(f, stats);
            draft
                .functions
                .push((std::mem::take(&mut f.sig), std::mem::take(&mut f.body)));
        }
        // Rebuild types, labels, use/def information and successors.
        draft.validate(pool)
    }

    pub(in super::super) fn optimize(self, pool: &BTreeMap<u32, Slot>, mode: &str) -> Result<Self> {
        let mut stats = Stats::default();
        let mut m = if mode == "--streams-local" {
            self.pass(pool, &mut stats, local)?
                .pass(pool, &mut stats, redirect)?
        } else if matches!(
            mode,
            "--streams-redirect" | "--streams-merge" | "--streams-color" | "--streams-values"
        ) {
            self.pass(pool, &mut stats, redirect)?
        } else {
            self.pass(pool, &mut stats, propagate)?
                .pass(pool, &mut stats, eliminate)?
        };
        if matches!(
            mode,
            "--streams-merge" | "--streams-color" | "--streams-values"
        ) {
            let mut counts = color::Counts::default();
            m = m.pass(pool, &mut stats, |f, _| color::color(f, mode, &mut counts))?;
            eprintln!("typed groups: {counts:?}");
        }
        if mode == "--streams-reuse" {
            m = m
                .pass(pool, &mut stats, reuse)?
                .pass(pool, &mut stats, propagate)?
                .pass(pool, &mut stats, eliminate)?;
        }
        eprintln!("shared optimization: {stats:?}");
        Ok(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::*;

    fn signature(id: usize, outputs: Vec<Slot>) -> Signature {
        let byte = c::Type::UInt(c::UInt::U8);
        let size = c::Type::UInt(c::UInt::Usize);
        Signature {
            id,
            types: BTreeMap::from([
                (2, size),
                (3, size),
                (4, byte),
                (5, byte),
                (6, byte),
                (7, byte),
            ]),
            args: vec![2, 3, 4],
            outputs,
        }
    }
    fn optimized(body: Vec<Step>, mode: &str) -> Vec<Step> {
        let pool = BTreeMap::new();
        let mut draft = Draft::default();
        draft.begin(signature(0, vec![5, 6]));
        draft.body = vec![Label(9), Copy(5, 4), Copy(6, 4), Return];
        draft.end();
        draft.begin(signature(1, vec![7]));
        draft.body = body;
        draft.end();
        let m = draft
            .validate(&pool)
            .unwrap()
            .optimize(&pool, mode)
            .unwrap();
        m.functions.into_iter().last().unwrap().body
    }
    fn read(dst: Slot) -> Step {
        Read {
            dst,
            index: 2,
            table: false,
        }
    }
    fn reads(body: Vec<Step>) -> usize {
        optimized(body, "--streams-reuse")
            .iter()
            .filter(|s| matches!(s, Read { .. }))
            .count()
    }

    #[test]
    fn local_forwarding_respects_snapshots_and_return_slots() {
        let b = optimized(
            vec![Label(1), Copy(5, 4), read(4), Copy(7, 5), Return],
            "--streams-local",
        );
        assert!(matches!(
            &b[..],
            [
                Label(1),
                Copy(5, 4),
                Read { dst: 4, .. },
                Copy(7, 5),
                Return
            ]
        ));
        let b = optimized(
            vec![Label(1), Copy(5, 4), Copy(6, 5), Copy(7, 6), Return],
            "--streams-local",
        );
        assert!(matches!(&b[..], [Label(1), Copy(7, 4), Return]));
    }

    #[test]
    fn checked_add_reuse_preserves_first_overflow_and_rejects_stale_values() {
        use c::{Type, UInt, ValueId as V};
        let t = Type::UInt(UInt::U32);
        let add = |dst| {
            let kernel = c::Function {
                parameters: vec![t, t],
                result: t,
                blocks: vec![c::Block {
                    parameters: vec![(V(0), t), (V(1), t)],
                    instructions: vec![c::Instruction {
                        result: V(2),
                        operation: c::Operation::Binary {
                            ty: UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: V(0),
                            right: V(1),
                        },
                    }],
                    terminator: c::Terminator::Return(V(2)),
                }],
            }
            .validate(c::PointerWidth::Bits64)
            .unwrap();
            Step::scalar(dst, kernel, vec![2, 3]).unwrap()
        };
        for update in [false, true] {
            let mut d = Draft::default();
            d.begin(Signature {
                id: 0,
                types: (2..=5).map(|s| (s, t)).collect(),
                args: vec![2, 3],
                outputs: vec![5],
            });
            d.body = vec![Label(1), add(4)];
            if update {
                d.body.push(Copy(2, 3));
            }
            d.body.extend([add(5), Return]);
            d.end();
            let pool = BTreeMap::new();
            let m = d
                .validate(&pool)
                .unwrap()
                .optimize(&pool, "--streams-reuse")
                .unwrap();
            let b = &m.functions[0].body;
            assert!(matches!(b[1], Scalar { dst: 4, .. }));
            assert_eq!(
                b.iter().filter(|s| matches!(s, Scalar { .. })).count(),
                if update { 2 } else { 1 }
            );
        }
    }

    #[test]
    fn redirect_only_dead_results_with_no_side_entry() {
        let body = optimized(
            vec![Label(1), read(5), Copy(6, 5), Copy(7, 6), Return],
            "--streams-redirect",
        );
        assert!(matches!(&body[..], [Label(1), Read { dst: 7, .. }, Return]));
        for tail in [
            vec![IfEqual(2, 3, 2), Return, Label(2), Copy(7, 5), Return],
            vec![Jump(2), Label(2), Copy(7, 5), Return],
        ] {
            let mut steps = vec![Label(1), read(5), Copy(7, 5)];
            steps.extend(tail);
            let b = optimized(steps, "--streams-redirect");
            assert!(matches!(b[1], Read { dst: 5, .. }));
        }
        let b = optimized(
            vec![
                Label(1),
                Copy(5, 4),
                IfEqual(2, 3, 2),
                read(5),
                Label(2),
                Copy(7, 5),
                Return,
            ],
            "--streams-redirect",
        );
        assert!(matches!(b[3], Read { dst: 5, .. }));
    }

    #[test]
    fn later_loop_iteration_needs_old_result() {
        let b = optimized(
            vec![
                Label(1),
                Copy(5, 4),
                Label(2),
                IfEqual(4, 5, 3),
                read(5),
                Copy(7, 5),
                Jump(2),
                Label(3),
                Copy(7, 4),
                Return,
            ],
            "--streams-redirect",
        );
        assert!(matches!(b[4], Read { dst: 5, .. }));
    }

    #[test]
    fn preserve_first_trap_even_if_its_value_dies() {
        let b = optimized(
            vec![
                Label(1),
                read(5),
                Copy(6, 5),
                Copy(7, 6),
                Copy(7, 4),
                Return,
            ],
            "--streams-reuse",
        );
        assert!(matches!(
            &b[..],
            [Label(1), Read { dst: 5, .. }, Copy(7, 4), Return]
        ));
        assert_eq!(reads(vec![Label(1), read(5), read(7), Return]), 1);
        assert_eq!(
            reads(vec![
                Label(1),
                read(5),
                Read {
                    dst: 7,
                    index: 2,
                    table: true
                },
                Return
            ]),
            2
        );
    }

    #[test]
    fn both_paths_must_agree_on_holder_and_index() {
        assert_eq!(
            reads(vec![
                Label(1),
                read(5),
                IfEqual(2, 3, 2),
                Copy(2, 3),
                Label(2),
                read(7),
                Return
            ]),
            2
        );
        assert_eq!(
            reads(vec![
                Label(1),
                read(5),
                IfEqual(2, 3, 2),
                Copy(5, 4),
                Label(2),
                read(7),
                // Observe the holder so elimination cannot discard the overwrite.
                IfEqual(5, 4, 3),
                Trap,
                Label(3),
                Return
            ]),
            2
        );
        assert_eq!(
            reads(vec![
                Label(1),
                IfEqual(2, 3, 2),
                read(5),
                Jump(3),
                Label(2),
                read(5),
                Label(3),
                read(7),
                Return
            ]),
            2
        );
    }

    #[test]
    fn reuse_does_not_cross_index_changes_on_backedges() {
        assert_eq!(
            reads(vec![
                Label(1),
                read(5),
                Label(2),
                read(7),
                IfEqual(2, 3, 3),
                Copy(2, 3),
                Jump(2),
                Label(3),
                Return
            ]),
            2
        );
    }

    #[test]
    fn call_kills_all_record_fields_but_preserves_copies_of_old_values() {
        let b = optimized(
            vec![
                Label(1),
                read(6),
                Copy(7, 6),
                Call {
                    callee: 0,
                    args: vec![2, 3, 4],
                    dst: 5,
                },
                read(5),
                Return,
            ],
            "--streams-reuse",
        );
        assert!(matches!(
            &b[..],
            [
                Label(1),
                Read { dst: 6, .. },
                Copy(7, 6),
                Call { .. },
                Read { dst: 5, .. },
                Return
            ]
        ));
    }

    #[test]
    fn equal_copies_can_share_until_an_independent_write() {
        let b = optimized(
            vec![Label(1), Copy(5, 4), Copy(6, 5), Copy(7, 6), Return],
            "--streams-merge",
        );
        // The input and the result retain distinct ABI positions.
        assert!(matches!(&b[..], [Label(1), Copy(7, 4), Return]));
        for mode in ["--streams-merge", "--streams-values", "--streams-color"] {
            let b = optimized(
                vec![
                    Label(1),
                    Copy(5, 4),
                    Copy(6, 5),
                    read(4),
                    Copy(7, 6),
                    Return,
                ],
                mode,
            );
            // Although the new value of 4 is dead the read can fail,
            // and a successful read must not overwrite the snapshot.
            assert!(matches!(
                &b[..],
                [Label(1), Copy(7, 4), Read { dst: 4, .. }, Return]
            ));
        }
    }

    #[test]
    fn branch_and_back_edge_separate_live_locals() {
        for mode in ["--streams-merge", "--streams-values", "--streams-color"] {
            let b = optimized(
                vec![
                    Label(1),
                    Copy(5, 4),
                    Label(2),
                    IfEqual(5, 4, 3),
                    Trap,
                    Label(3),
                    read(4),
                    IfEqual(2, 3, 2),
                    Copy(7, 5),
                    Return,
                ],
                mode,
            );
            assert!(matches!(b[1], Copy(7, 4)));
            assert!(b.iter().any(|op| matches!(op, IfEqual(7, 4, 3))));
            assert!(b.iter().any(|op| matches!(op, Read { dst: 4, .. })));
        }
    }

    #[test]
    fn pin_every_field_of_a_call_result() {
        for mode in ["--streams-merge", "--streams-values", "--streams-color"] {
            let b = optimized(
                vec![
                    Label(1),
                    Call {
                        callee: 0,
                        args: vec![2, 3, 4],
                        dst: 5,
                    },
                    Copy(7, 6),
                    Return,
                ],
                mode,
            );
            assert!(matches!(
                &b[..],
                [Label(1), Call { dst: 5, .. }, Copy(7, 6), Return]
            ));
        }
    }

    #[test]
    fn duplicate_snapshot_must_survive_interfering_paths() {
        let b = optimized(
            vec![
                Label(1),
                Copy(5, 4),
                IfEqual(2, 3, 2),
                read(4),
                Jump(3),
                Label(2),
                read(5),
                Label(3),
                IfEqual(5, 4, 4),
                Trap,
                Label(4),
                Copy(7, 5),
                Return,
            ],
            "--streams-color",
        );
        assert!(b.iter().any(|op| matches!(op, IfEqual(7, 4, 4))));
        assert!(b.iter().any(|op| matches!(op, Read { dst: 7, .. })));
    }
}
