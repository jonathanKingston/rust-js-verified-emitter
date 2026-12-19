//! A validated, acyclic call graph permits reuse of a callee's last
//! successful result. An annotation never moves a call or a checked effect.
//! Each backend can still take an independent snapshot for any field.
use super::*;

#[derive(Default)]
pub(super) struct Plan {
    // Caller local -> (function ID, logical output index).
    pub(super) fields: BTreeMap<Slot, (usize, usize)>,
}

#[derive(Debug, Default)]
struct Stats {
    calls: usize,
    fields: usize,
    forwarded: usize,
    wide: usize,
    pinned: usize,
    overlap: usize,
}

impl Module {
    pub(in super::super) fn plan_results(&mut self, wide_only: bool) {
        let mut reaches = BTreeMap::<usize, BTreeSet<usize>>::new();
        let mut stats = Stats::default();
        // Validation establishes callee-before-caller order. Include the
        // direct call itself even when the callee has no outgoing edges.
        for f in &mut self.functions {
            let mut touched = BTreeSet::from([f.sig.id]);
            let mut calls = Vec::new();
            let mut defined = BTreeSet::new();
            let mut pinned: BTreeSet<_> =
                f.sig.args.iter().chain(&f.sig.outputs).copied().collect();
            for (i, op) in f.body.iter().enumerate() {
                for &d in &f.flow[i].writes {
                    if !defined.insert(d) {
                        pinned.insert(d);
                    }
                }
                if let Step::Call { callee, .. } = op {
                    touched.extend(&reaches[callee]);
                    calls.push((i, *callee));
                }
            }
            reaches.insert(f.sig.id, touched);
            if calls.is_empty() {
                continue;
            }
            let live = reuse::live_after(f, false);
            for &(at, target) in &calls {
                let results = &f.flow[at].writes;
                if wide_only && results.len() == 1 {
                    continue;
                }
                stats.calls += 1;
                stats.fields += results.len();
                for (k, &d) in results.iter().enumerate() {
                    // Must-initialization + one static definition => the
                    // producing call dominates every reachable use. On a
                    // back edge it refreshes the value on each execution.
                    if pinned.contains(&d) {
                        stats.pinned += 1;
                        continue;
                    }
                    // An argument can read the previous result right up to
                    // CALL. Only a use after a clobber requires a snapshot.
                    if calls.iter().any(|&(j, callee)| {
                        at != j && live[j].contains(&d) && reaches[&callee].contains(&target)
                    }) {
                        stats.overlap += 1;
                        continue;
                    }
                    f.results.fields.insert(d, (target, k));
                    stats.forwarded += 1;
                    stats.wide += usize::from(results.len() > 1);
                }
            }
        }
        eprintln!("result forwarding: {stats:?}");
    }
}

impl Plan {
    pub(super) fn assemble(&self, op: &Step, p: &mut Program) {
        let start = p.code.len();
        op.assemble(&mut p.code, &p.layouts);
        if self.fields.is_empty() {
            return;
        }
        // Frame ranges are disjoint. Map only source operands in the
        // caller. The call still receives its arguments before it executes.
        let source = |x| match self.fields.get(&x) {
            Some(&(id, field)) => p.layouts[&id].output + field,
            None => x,
        };
        if let Step::Call { callee, args, .. } = op {
            let first = start + args.len() + 1;
            let mut end = first;
            for j in first..p.code.len() {
                let ins = p.code[j];
                debug_assert_eq!(ins.op, MOV);
                if let Some(&(id, field)) = self.fields.get(&ins.dst) {
                    debug_assert_eq!(*callee, id);
                    debug_assert_eq!(ins.x, p.layouts[&id].output + field);
                } else {
                    p.code[end] = ins;
                    end += 1;
                }
            }
            p.code.truncate(end);
        }
        for ins in &mut p.code[start..] {
            ins.x = source(ins.x);
            ins.y = source(ins.y);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Step::*;

    fn define(d: &mut Draft, id: usize, args: &[Slot], outputs: &[Slot], ops: Vec<Step>) {
        d.begin(Signature {
            id,
            args: args.to_vec(),
            outputs: outputs.to_vec(),
            types: (2..=12).map(|s| (s, c::Type::UInt(c::UInt::U32))).collect(),
        });
        d.body = vec![Label(id)];
        d.body.extend(ops);
        d.body.push(Return);
        d.end();
    }

    fn call(callee: usize, arg: Slot, dst: Slot) -> Step {
        Call {
            callee,
            args: vec![arg],
            dst,
        }
    }

    fn plan(body: Vec<Step>) -> BTreeMap<Slot, (usize, usize)> {
        let mut d = Draft::default();
        define(&mut d, 1, &[2], &[3, 4], vec![Copy(3, 2), Copy(4, 2)]);
        define(&mut d, 2, &[2], &[5], vec![call(1, 2, 3), Copy(5, 4)]);
        define(&mut d, 3, &[2], &[12], body);
        let mut m = d.validate(&BTreeMap::new()).unwrap();
        m.plan_results(false);
        m.functions.pop().unwrap().results.fields
    }

    #[test]
    fn retain_only_overlapping_fields_across_nested_calls() {
        for target in [1, 2] {
            let p = plan(vec![call(1, 2, 3), call(target, 4, 5), Copy(12, 3)]);
            assert!(!p.contains_key(&3));
            assert_eq!(p[&4], (1, 1));
            assert_eq!(p[&5], (target, 0));
        }
    }

    #[test]
    fn clobber_on_one_arm_or_the_next_iteration_is_enough() {
        let p = plan(vec![
            call(1, 2, 3),
            IfEqual(2, 3, 8),
            call(2, 2, 5),
            Label(8),
            Copy(12, 3),
        ]);
        assert!(!p.contains_key(&3));
        let p = plan(vec![
            call(1, 2, 3),
            Label(8),
            Copy(12, 3),
            call(2, 2, 5),
            IfEqual(2, 5, 8),
        ]);
        assert!(!p.contains_key(&3));
    }

    #[test]
    fn refresh_each_iteration_without_aliasing_arguments_outputs_or_reassignments() {
        let p = plan(vec![Label(9), call(1, 2, 3), Copy(12, 3), IfEqual(4, 2, 9)]);
        assert_eq!(p.len(), 2);
        let p = plan(vec![call(1, 2, 2), Copy(3, 2), call(1, 3, 11)]);
        assert_eq!(p, BTreeMap::from([(11, (1, 0))]));
    }
}
