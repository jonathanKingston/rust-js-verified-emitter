//! Allocate private temporaries after fusion. Arguments and results keep
//! their ABI slots. All values here fit the same f64 register representation.
use super::*;
use std::collections::VecDeque;

// At this point INC has an implicit source. NEXT writes two slots only
// on the success edge. A failed read must preserve their old contents.
fn conflicts(
    code: &[Ins],
    labels: usize,
    eligible: &BTreeSet<Slot>,
) -> BTreeMap<Slot, BTreeSet<Slot>> {
    let mut at = vec![None; labels + 1];
    for (i, op) in code.iter().enumerate() {
        if op.op == LABEL {
            at[op.label] = Some(i);
        }
    }
    let mut pred = vec![vec![]; code.len() + 1];
    for (i, op) in code.iter().enumerate() {
        assert!(matches!(
            op.op,
            LABEL | RET..=NEXT | SUBTRACT | REMAINDER | MULTIPLY
        ));
        if !matches!(op.op, RET | TRAP | JMP) {
            pred[i + 1].push(i);
        }
        // Private slots of a callee are in a disjoint frame. The
        // caller's live registers survive the call along fallthrough.
        if !matches!(op.op, CALL | LABEL) && op.label != 0 {
            pred[at[op.label].expect("unresolved branch")].push(i);
        }
    }
    let mut live = vec![BTreeSet::new(); code.len()];
    let mut work: VecDeque<_> = (0..code.len()).rev().collect();
    while let Some(i) = work.pop_front() {
        let op = code[i];
        let mut before = live[i].clone();
        if !matches!(op.op, INC | NEXT) {
            before.remove(&op.dst);
        }
        for s in [op.x, op.y] {
            if eligible.contains(&s) {
                before.insert(s);
            }
        }
        if op.op == INC && eligible.contains(&op.dst) {
            before.insert(op.dst);
        }
        for &j in &pred[i] {
            let len = live[j].len();
            live[j].extend(&before);
            if live[j].len() != len {
                work.push_back(j);
            }
        }
    }
    let mut edges: BTreeMap<Slot, BTreeSet<Slot>> = BTreeMap::new();
    let mut separate = |a, b| {
        if a != b && eligible.contains(&a) && eligible.contains(&b) {
            edges.entry(a).or_default().insert(b);
            edges.entry(b).or_default().insert(a);
        }
    };
    for (op, after) in code.iter().zip(live) {
        if op.op == NEXT {
            separate(op.dst, op.x);
        }
        for s in after {
            if op.op != MOV || op.x != s {
                separate(op.dst, s);
            }
            if op.op == NEXT {
                separate(op.x, s);
            }
        }
    }
    edges
}

pub(super) fn allocate(p: &mut Program) {
    let mut frames = Vec::new();
    let mut eligible = BTreeSet::new();
    for f in p.layouts.values() {
        let start = f.output + f.fields.len().max(1);
        let args: BTreeSet<_> = f.args.iter().map(|(_, s)| *s).collect();
        let frame: Vec<_> = (start..f.end).filter(|s| !args.contains(s)).collect();
        eligible.extend(frame.iter().copied());
        frames.push(frame);
    }
    let used: BTreeSet<_> = p.code.iter().flat_map(|i| [i.dst, i.x, i.y]).collect();
    eligible.retain(|s| used.contains(s));
    let edges = conflicts(&p.code, p.labels, &eligible);
    let mut slots: Vec<_> = (0..p.slots).collect();
    let mut total = 0;
    for frame in frames {
        let mut colors = Vec::new();
        for x in frame.into_iter().filter(|s| eligible.contains(s)) {
            let unavailable: BTreeSet<_> = edges
                .get(&x)
                .into_iter()
                .flatten()
                .map(|&s| slots[s])
                .collect();
            if let Some(&s) = colors.iter().find(|&s| !unavailable.contains(s)) {
                slots[x] = s;
            } else {
                colors.push(x);
            }
        }
        total += colors.len();
    }
    for (x, others) in edges {
        assert!(others.iter().all(|&s| slots[x] != slots[s]));
    }
    let len = p.code.len();
    p.code.retain_mut(|op| {
        op.dst = slots[op.dst];
        op.x = slots[op.x];
        op.y = slots[op.y];
        op.op != MOV || op.dst != op.x
    });
    eprintln!(
        "late temporaries: {} to {total}, omitted {} moves",
        eligible.len(),
        len - p.code.len()
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    fn uses(x: Slot) -> Ins {
        Ins::new(MOV, 9, x, NONE)
    }
    fn put(x: Slot) -> Ins {
        Ins::new(MOV, x, 9, NONE)
    }
    fn clash(code: &[Ins]) -> bool {
        let edges = conflicts(code, 2, &BTreeSet::from([2, 3]));
        edges.get(&2).is_some_and(|s| s.contains(&3))
    }
    #[test]
    fn implicit_read_and_both_next_edges() {
        let inc = Ins::new(INC, 2, NONE, NONE);
        let next = Ins {
            op: NEXT,
            dst: 2,
            x: 3,
            y: NONE,
            label: 1,
        };
        let end = Ins::jump(LABEL, 1, NONE, NONE);
        assert!(clash(&[put(3), inc]));
        assert!(clash(&[next, end]));
        let other = Ins { x: 8, ..next };
        assert!(clash(&[put(3), other, put(2), end, uses(2)]));
        assert!(clash(&[other, uses(3), end]));
        assert!(!clash(&[put(3), uses(3), put(2), inc]));
    }
    #[test]
    fn preserve_across_loop_and_call() {
        let label = Ins::jump(LABEL, 1, NONE, NONE);
        let back = Ins::jump(JMP, 1, NONE, NONE);
        let call = Ins::jump(CALL, 2, NONE, NONE);
        assert!(clash(&[label, uses(3), put(2), back]));
        assert!(clash(&[put(3), call, uses(2)]));
    }
}
