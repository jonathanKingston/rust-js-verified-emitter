//! Remove redundant entry initialization and shorten jumps to terminal
//! instructions in the shared-tail graph. Independent opt-in passes.
use super::*;

// Only externally entered roots start with a clean frame. Every label
// with an incoming edge (even an internal backedge) ends the scan.
// Stop at the first nonzero write, nonlocal destination or possible
// argument alias. The loader installs the arguments after clearing.
pub(super) fn clear(p: &mut Program) -> usize {
    let Some(&zero) = p.pool.get(&0) else {
        return 0;
    };
    let entries = p.exports.iter().map(|(_, f)| (f.label, f)).collect();
    let before = p.code.len();
    remove(&mut p.code, &entries, zero);
    before - p.code.len()
}

fn remove(code: &mut Vec<Ins>, entries: &BTreeMap<usize, &Layout>, zero: Slot) {
    let incoming: BTreeSet<_> = code
        .iter()
        .filter(|i| i.op != LABEL && i.label != 0)
        .map(|i| i.label)
        .collect();
    let mut frame = None;
    let mut boundary = true;
    code.retain(|i| {
        if i.op == LABEL {
            frame = if boundary && !incoming.contains(&i.label) {
                entries.get(&i.label).copied()
            } else {
                None
            };
            // Another label at the same address could also accept a jump.
            boundary = false;
            return true;
        }
        boundary = matches!(i.op, RET | TRAP | JMP);
        if let Some(f) = frame
            && i.op == MOV
            && i.x == zero
            && (f.output..f.end).contains(&i.dst)
            && !f.args.iter().any(|&(_, slot)| slot == i.dst)
        {
            return false;
        }
        frame = None;
        true
    });
}

// A one-byte terminal is cheaper than jumping to it. Unlike cloning an
// arbitrary continuation, it has no fallthrough, slot use or distinct ABI.
pub(super) fn terminals(code: &mut [Ins], labels: usize) -> usize {
    let mut targets = vec![None; labels + 1];
    let mut next = None;
    for i in code.iter().rev() {
        if i.op == LABEL {
            targets[i.label] = next;
        } else {
            next = matches!(i.op, RET | TRAP).then_some(*i);
        }
    }
    let mut count = 0;
    for i in code {
        if i.op == JMP
            && let Some(end) = targets[i.label]
        {
            *i = end;
            count += 1;
        }
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;

    fn label(n: usize) -> Ins {
        Ins::jump(LABEL, n, 0, 0)
    }
    fn zero(d: usize) -> Ins {
        Ins::new(MOV, d, 10, 0)
    }
    fn ret() -> Ins {
        Ins::new(RET, 0, 0, 0)
    }

    #[test]
    fn clear_stops_at_arguments_and_control_flow() {
        let f = Layout {
            args: vec![(Word, 4)],
            result: Word,
            output: 2,
            end: 7,
            fields: vec![],
            label: 1,
        };
        let entries = BTreeMap::from([(1, &f)]);
        let mut code = vec![label(1), zero(2), zero(3), zero(4), zero(5), ret()];
        remove(&mut code, &entries, 10);
        assert_eq!(code.len(), 4);
        assert_eq!(code[1].dst, 4);
        for prefix in [
            vec![label(2)],
            vec![Ins::jump(CALL, 1, 0, 0), ret()],
            vec![zero(3)],
            vec![Ins::jump(JMP, 1, 0, 0)],
        ] {
            let mut code = prefix;
            code.extend([label(1), zero(2), ret()]);
            let n = code.len();
            remove(&mut code, &entries, 10);
            assert_eq!(code.len(), n);
        }
        for stop in [
            label(2),
            zero(8),
            Ins::new(MOV, 3, 11, 0),
            Ins::new(INC, 5, 0, 0),
        ] {
            let mut code = vec![label(1), zero(2), stop, zero(3), ret()];
            remove(&mut code, &entries, 10);
            assert_eq!(code.len(), 4);
            assert_eq!(code[2].dst, 3);
        }
    }

    #[test]
    fn inline_only_unconditional_jumps() {
        let mut code = [
            Ins::jump(JMP, 1, 0, 0),
            Ins::jump(JE, 1, 2, 3),
            Ins::jump(CALL, 2, 0, 0),
            Ins::jump(JMP, 3, 0, 0),
            label(1),
            label(2),
            ret(),
            label(3),
            Ins::new(TRAP, 0, 0, 0),
        ];
        assert_eq!(terminals(&mut code, 3), 2);
        assert_eq!(
            code.map(|i| i.op),
            [RET, JE, CALL, TRAP, LABEL, LABEL, RET, LABEL, TRAP]
        );
    }
}
