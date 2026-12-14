//! Branch relaxation. Start with every eligible branch short, then widen
//! branches until no remaining displacement exceeds its one-byte range.
//! Widening a branch never shrinks the span of another branch.
use super::*;

const BIAS: isize = BRANCH_BIAS as isize;

pub(super) fn relax(
    mut bytes: Vec<u8>,
    size: usize,
    labels: &[usize],
    patches: &[(usize, usize)],
    branches: &[(usize, usize, usize)],
) -> Result<Vec<u8>> {
    for &(_, target) in patches {
        if labels[target] == 0 || labels[target] >= bytes.len() {
            return Err("unresolved target".into());
        }
    }
    // The two-byte targets of exported functions and match arms are
    // relocated, but remain absolute for constant-time table indexing.
    let mut omit = vec![false; bytes.len()];
    for &(_, field, _) in branches {
        omit[field + 1] = true;
    }
    let mut address = vec![0; bytes.len()];
    let mut passes = 0;
    let length = loop {
        passes += 1;
        let mut next = 0usize;
        for (a, &skip) in address.iter_mut().zip(&omit) {
            *a = next;
            next += usize::from(!skip);
        }
        let mut changed = false;
        for &(_, field, label) in branches {
            let disp = address[labels[label]] as isize - address[field] as isize;
            if omit[field + 1] && u8::try_from(disp + BIAS).is_err() {
                omit[field + 1] = false;
                changed = true;
            }
        }
        if !changed {
            break u16::try_from(next)?;
        }
    };
    bytes[size..size + 2].copy_from_slice(&length.to_le_bytes());
    for &(field, label) in patches {
        let dest = address[labels[label]];
        if omit[field + 1] {
            bytes[field] = u8::try_from(dest as isize - address[field] as isize + BIAS)?;
        } else {
            bytes[field..field + 2].copy_from_slice(&u16::try_from(dest)?.to_le_bytes());
        }
    }
    for &(start, field, _) in branches {
        if omit[field + 1] {
            bytes[start] |= 128;
        }
    }
    let before = bytes.len();
    let mut i = 0;
    bytes.retain(|_| {
        i += 1;
        !omit[i - 1]
    });
    debug_assert_eq!(bytes.len(), usize::from(length));
    eprintln!(
        "short {} {} {}",
        before - bytes.len(),
        branches.len(),
        passes
    );
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn example(target: usize) -> Vec<u8> {
        let mut bytes = vec![RET; 400];
        bytes[99] = JMP;
        relax(bytes, 2, &[0, target], &[(100, 1)], &[(99, 100, 1)]).unwrap()
    }

    #[test]
    fn signed_range_and_forward_relocation() {
        // Positions after the branch move back one byte if it is short.
        for (target, encoded) in [(36, 0), (99, 63), (102, 65), (292, 255)] {
            let code = example(target);
            assert_eq!(code.len(), 399);
            assert_eq!(code[99], JMP | 128);
            assert_eq!(code[100], encoded);
        }
        for target in [35, 293] {
            let code = example(target);
            assert_eq!(code.len(), 400);
            assert_eq!(code[99], JMP);
            assert_eq!(u16::from_le_bytes([code[100], code[101]]) as usize, target);
        }
    }

    #[test]
    fn widening_one_call_can_force_another_branch_wide() {
        let mut bytes = vec![RET; 500];
        bytes[99] = JMP;
        bytes[199] = CALL;
        bytes[309] = JMP;
        let code = relax(
            bytes,
            2,
            &[0, 293, 499, 301],
            &[(8, 2), (100, 1), (200, 2), (310, 3)],
            &[(99, 100, 1), (199, 200, 2), (309, 310, 3)],
        )
        .unwrap();
        // Both short candidates initially put label 1 at offset 291.
        // CALL must widen, pushing it out of range. The last JMP stays short.
        assert_eq!(code.len(), 499);
        assert_eq!(code[99], JMP);
        assert_eq!(code[199], CALL);
        assert_eq!(code[309], JMP | 128);
        assert_eq!(code[310], 55);
        assert_eq!(code[8..10], 498u16.to_le_bytes());
        assert_eq!(code[100..102], 293u16.to_le_bytes());
        assert_eq!(code[200..202], 498u16.to_le_bytes());
        assert_eq!(code[2..4], 499u16.to_le_bytes());
    }

    #[test]
    fn unresolved_target_is_not_a_short_jump() {
        assert!(relax(vec![0; 10], 2, &[0, 0], &[(5, 1)], &[(4, 5, 1)]).is_err());
    }
}
