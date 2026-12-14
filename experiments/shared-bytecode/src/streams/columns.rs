//! Transport for already relocated compact and guarded streams. The
//! transformation preserves every original instruction address after
//! unpacking. No interpreter changes or program-specific code needed.
use super::*;

pub(super) const SCALE: u8 = 25;

fn take<'a>(b: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (head, tail) = b.split_at_checked(n).ok_or("short transport input")?;
    *b = tail;
    Ok(head)
}
fn byte(b: &mut &[u8]) -> Result<u8> {
    Ok(take(b, 1)?[0])
}
fn word(b: &mut &[u8]) -> Result<usize> {
    Ok(u16::from_le_bytes(take(b, 2)?.try_into()?) as usize)
}

fn name(b: &mut &[u8], names: &mut Vec<u8>) -> Result<()> {
    let len = byte(b)? as usize;
    let s = take(b, len)?;
    if s.contains(&0) {
        return Err("NUL in stream name".into());
    }
    names.extend(s);
    names.push(0);
    Ok(())
}

// Replace each length byte by one terminator. Move the original length
// check to the footer, using its two bytes for the size of the name block.
fn header(src: &[u8], mode: u8) -> Result<Vec<u8>> {
    let mut b = &src[2..];
    let data = word(&mut b)?;
    take(&mut b, data)?;
    for _ in 0..byte(&mut b)? {
        while byte(&mut b)? >= 128 {}
    }
    let mut out = src[..src.len() - b.len()].to_vec();
    out[1] = mode;
    let mut names = vec![];
    let count = byte(&mut b)?;
    let mut meta = vec![count];
    for _ in 0..count {
        name(&mut b, &mut names)?;
        meta.extend(take(&mut b, 2)?);
        let args = byte(&mut b)?;
        meta.push(args);
        meta.extend(take(&mut b, 2 * args as usize + 1)?);
        let fields = byte(&mut b)?;
        meta.push(fields);
        if fields == 0 {
            meta.push(byte(&mut b)?);
        }
        for _ in 0..fields {
            name(&mut b, &mut names)?;
            meta.push(byte(&mut b)?);
        }
    }
    if word(&mut b)? != src.len() {
        return Err("wrong canonical length".into());
    }
    out.extend(u16::try_from(names.len())?.to_le_bytes());
    out.extend(names);
    out.extend(meta);
    assert_eq!(out.len() + b.len(), src.len());
    Ok(out)
}

fn zigzag(d: u8) -> u8 {
    (d << 1) ^ ((d as i8 >> 7) as u8)
}

pub(super) fn pack(src: &[u8]) -> Result<Vec<u8>> {
    if !src.starts_with(&[4, compact::FULL]) {
        return Err("unexpected base stream".into());
    }
    let mut out = header(src, SCALE)?;
    let mut b = &src[out.len()..];
    {
        // Opcode, destination, x, y, short, long, table ranges, cells.
        // Guarded searches also put their fixed key lists in ranges.
        let mut cols: [Vec<u8>; 8] = Default::default();
        while !b.is_empty() {
            let tag = byte(&mut b)?;
            cols[0].push(tag);
            let op = tag & 63;
            let slots = match op {
                RET..=CALL | 48..=63 => 0,
                INC | 32..=47 => 1,
                MATCH | 25 | 26 => 2,
                MOV | INDEX | NOT | TABLE | NEXT => 3,
                JE..=JGT | JGE | JLE => 6,
                ADD..=GT => 7,
                SUBTRACT | REMAINDER => 7,
                MULTIPLY => 7,
                _ => return Err("unknown transport opcode".into()),
            };
            for j in 0..3 {
                if slots & (1 << j) != 0 {
                    cols[j + 1].push(byte(&mut b)?);
                }
            }
            if op == MATCH {
                let range = take(&mut b, 2)?;
                cols[6].extend(range);
                cols[7].extend(take(&mut b, 2 * (range[1] as usize + 1))?);
            } else if tag & 64 != 0
                || matches!(op, JMP | CALL | JE..=JGT | JGE | JLE | NEXT | 25 | 26)
            {
                if tag & 128 != 0 {
                    cols[4].push(byte(&mut b)?);
                } else {
                    cols[5].extend(take(&mut b, 2)?);
                }
            }
        }
        {
            for col in &mut cols[1..=2] {
                let mut prev = 0;
                for x in col {
                    let next = *x;
                    *x = zigzag(next.wrapping_sub(prev));
                    prev = next;
                }
            }
            for x in &mut cols[3] {
                *x = !*x;
            }
            for x in &mut cols[4] {
                *x = x.wrapping_sub(BRANCH_BIAS);
            }
        }
        let mut footer = vec![];
        for (i, col) in cols.iter().enumerate() {
            if i > 0 {
                footer.extend(u16::try_from(out.len())?.to_le_bytes());
            }
            out.extend(col);
        }
        assert_eq!(out.len(), src.len());
        out.extend(footer);
    }
    out.extend(u16::try_from(src.len())?.to_le_bytes());
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn every_slot_transition() {
        for prev in 0u8..=255 {
            for x in 0u8..=255 {
                let z = zigzag(x.wrapping_sub(prev));
                let d = (z >> 1) ^ 0u8.wrapping_sub(z & 1);
                assert_eq!(prev.wrapping_add(d), x);
            }
        }
    }
    #[test]
    fn reject_ambiguous_names_and_short_input() {
        assert!(name(&mut &[1, 0][..], &mut vec![]).is_err());
        assert!(name(&mut &[2, 65][..], &mut vec![]).is_err());
        assert!(pack(&[4, compact::FULL, 0]).is_err());
        assert!(pack(&[4, 0]).is_err());
    }
}
