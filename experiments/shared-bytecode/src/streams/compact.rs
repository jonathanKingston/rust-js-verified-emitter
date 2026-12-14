//! Short forms for frequently occurring scalar operations, and a
//! checked increment or move with an optional unconditional successor.
use super::*;

pub(super) const FULL: u8 = 11;
const ZERO: u8 = 25;
const NONZERO: u8 = 26;
const SMALL: u8 = 32;
const BUMP: u8 = 48;
const THEN: u8 = 64;

// Use logical slots for constants. Preserve a group's full set of
// equality tests so it can still participate in dense table selection.
pub(super) fn immediate(p: &mut Program) {
    let groups = matching::find(p);
    let small: BTreeMap<_, _> = p.pool.range(..16).map(|(&n, &s)| (s, n as u8)).collect();
    let mut end = 0;
    for (at, ins) in p.code.iter_mut().enumerate() {
        if let Some(group) = groups.get(&at) {
            end = at + group.count;
        }
        if at >= end {
            shorten(ins, &small);
        }
    }
}

fn shorten(i: &mut Ins, small: &BTreeMap<Slot, u8>) {
    if i.op == MOV
        && let Some(&n) = small.get(&i.x)
    {
        i.op = SMALL + n;
        i.x = NONE;
    } else if matches!(i.op, JE | JNE) && small.get(&i.y) == Some(&0) {
        i.op = if i.op == JE { ZERO } else { NONZERO };
        i.y = NONE;
    }
}

// The two operations must be physically adjacent. An intervening label
// can be a legal entry and must never be bypassed. Do this last, after
// the CFG passes, since the new branch has no fallthrough.
pub(super) fn fuse(code: &mut Vec<Ins>) {
    let mut out: Vec<Ins> = Vec::with_capacity(code.len());
    for i in std::mem::take(code) {
        if i.op == JMP
            && let Some(prev) = out.last_mut()
            && (matches!(prev.op, MOV | INC) || (SMALL..BUMP).contains(&prev.op))
        {
            prev.op |= THEN;
            prev.label = i.label;
        } else {
            out.push(i);
        }
    }
    *code = out;
}

// Decide only after physical allocation. The instruction still mentions
// its destination throughout liveness and slot assignment.
pub(super) fn bump(op: u8, dst: u8) -> Option<u8> {
    if op & !THEN == INC && (33..=48).contains(&dst) {
        Some((op & THEN) | (BUMP + (dst - 33)))
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn local_ranges() {
        for (n, tag) in [(33, 48), (48, 63)] {
            assert_eq!(bump(INC, n), Some(tag));
            assert_eq!(bump(INC | THEN, n), Some(tag | THEN));
        }
        assert_eq!(bump(INC, 32), None);
        assert_eq!(bump(INC, 49), None);
        assert_eq!(bump(SMALL, 33), None);
    }
    #[test]
    fn immediate_forms_only_match_literals() {
        let pool = BTreeMap::from([(7, 0), (8, 15)]);
        for (op, x, y, want) in [
            (JE, 3, 7, ZERO),
            (JNE, 3, 7, NONZERO),
            (JE, 3, 8, JE),
            (MOV, 7, 0, SMALL),
            (MOV, 8, 0, 47),
            (MOV, 15, 0, MOV),
        ] {
            let mut i = Ins::new(op, 2, x, y);
            shorten(&mut i, &pool);
            assert_eq!(i.op, want);
            if op != want {
                assert_eq!(i.y, NONE);
            }
        }
    }
    #[test]
    fn keep_branch_entries() {
        let mut code = vec![
            Ins::new(INC, 4, 0, 0),
            Ins::jump(JMP, 1, 0, 0),
            Ins::new(MOV, 2, 3, 0),
            Ins::jump(LABEL, 2, 0, 0),
            Ins::jump(JMP, 3, 0, 0),
        ];
        fuse(&mut code);
        assert_eq!(code.len(), 4);
        assert_eq!((code[0].op, code[0].label), (INC | THEN, 1));
        assert_eq!(code[1].op, MOV);
        assert_eq!(code[2].op, LABEL);
        assert_eq!(code[3].op, JMP);
    }
}
