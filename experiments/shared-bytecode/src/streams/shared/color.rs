//! Coalesce typed locals after redirection. Keep the function ABI and
//! each contiguous call result fixed. The backends see one renamed CFG.
use super::*;

#[derive(Default, Debug)]
pub(super) struct Counts {
    before: usize,
    after: usize,
    copies: usize,
    rejected: usize,
}

// Members are original logical slots. A candidate group must be free of
// conflicts with *every* member, including previously coalesced aliases.
struct Groups {
    root: BTreeMap<Slot, Slot>,
    members: BTreeMap<Slot, BTreeSet<Slot>>,
    conflicts: BTreeMap<Slot, BTreeSet<Slot>>,
    pinned: BTreeSet<Slot>,
}
impl Groups {
    fn new(f: &Function) -> Self {
        let mut pinned: BTreeSet<_> = f.sig.args.iter().chain(&f.sig.outputs).copied().collect();
        let mut conflicts: BTreeMap<Slot, BTreeSet<Slot>> = BTreeMap::new();
        let after = reuse::live_after(f, false);
        for (i, op) in f.body.iter().enumerate() {
            let writes = &f.flow[i].writes;
            if matches!(op, Step::Call { .. }) {
                pinned.extend(writes);
            }
            for &d in writes {
                for &s in &after[i] {
                    if s != d && f.sig.types.get(&s) == f.sig.types.get(&d) {
                        // Even a dead output of a checked read clobbers
                        // its destination. A copy can share its source
                        // until a later independent definition separates them.
                        if matches!(op, Step::Copy(_,x) if *x == s) {
                            continue;
                        }
                        conflicts.entry(d).or_default().insert(s);
                        conflicts.entry(s).or_default().insert(d);
                    }
                }
            }
        }
        Self {
            root: f.sig.types.keys().map(|&x| (x, x)).collect(),
            members: f
                .sig
                .types
                .keys()
                .map(|&x| (x, BTreeSet::from([x])))
                .collect(),
            conflicts,
            pinned,
        }
    }
    fn join(&mut self, a: Slot, b: Slot) -> bool {
        let (mut keep, mut drop) = (self.root[&a], self.root[&b]);
        if keep == drop {
            return true;
        }
        if self.pinned.contains(&drop) {
            if self.pinned.contains(&keep) {
                return false;
            }
            std::mem::swap(&mut keep, &mut drop);
        }
        if self.members[&drop].iter().any(|s| {
            self.conflicts
                .get(s)
                .is_some_and(|bad| !self.members[&keep].is_disjoint(bad))
        }) {
            return false;
        }
        let xs = self.members.remove(&drop).unwrap();
        for x in &xs {
            self.root.insert(*x, keep);
        }
        self.members.get_mut(&keep).unwrap().extend(xs);
        true
    }
}

pub(super) fn color(f: &mut Function, mode: &str, counts: &mut Counts) {
    let mut groups = Groups::new(f);
    counts.before += groups.members.len();
    // The validator already requires both operands of a copy to have
    // identical types. Exclude the literal pool and implicit slice length.
    for op in &f.body {
        if let Step::Copy(d, x) = op
            && f.sig.types.contains_key(x)
            && !groups.join(*x, *d)
        {
            counts.rejected += 1;
        }
    }
    if mode != "--streams-merge" {
        // Try the earliest same-type class, never combining ABI slots.
        let mut colors = Vec::new();
        for &d in f.sig.types.keys() {
            // Preserve private branch predicates and address temporaries
            // for the compare/branch and NEXT fusions.
            if mode == "--streams-values"
                && matches!(
                    f.sig.types[&d],
                    c::Type::Bool | c::Type::UInt(c::UInt::Usize)
                )
            {
                continue;
            }
            if groups.root[&d] == d
                && !colors
                    .iter()
                    .any(|&x| f.sig.types[&x] == f.sig.types[&d] && groups.join(x, d))
            {
                colors.push(d);
            }
        }
    }
    for (x, conflicts) in &groups.conflicts {
        assert!(conflicts.iter().all(|y| groups.root[x] != groups.root[y]));
    }
    assert!(groups.pinned.iter().all(|s| groups.root[s] == *s));
    f.sig.types.retain(|k, _| groups.root[k] == *k);
    counts.after += f.sig.types.len();
    f.body.retain_mut(|op| {
        reuse::rewrite_inputs(op, |s| {
            if let Some(&target) = groups.root.get(s) {
                *s = target;
            }
        });
        match op {
            Step::Copy(d, _) | Step::Read { dst: d, .. } | Step::Scalar { dst: d, .. } => {
                *d = groups.root[d]
            }
            _ => {}
        }
        if matches!(op, Step::Copy(d,x) if d==x) {
            counts.copies += 1;
            return false;
        }
        true
    });
}
