// Guard-side arithmetic must execute on the final false test, including empty
// input, and a continue must evaluate it again before the next indexed read.
pub fn guard_order(chunk: &[u8], mut ticks: u32) -> u32 {
    let mut offset = 0u32;
    while {
        ticks += 1;
        (offset as usize) < chunk.len()
    } {
        let byte = chunk[offset as usize];
        offset += 1;
        if byte == 10 {
            continue;
        }
        ticks += 1;
    }
    ticks
}

pub fn other_slice(chunk: &[u8], other: &[u8]) -> u32 {
    let mut offset = 0u32;
    while (offset as usize) < chunk.len() {
        let byte = other[offset as usize];
        offset += 1;
        if byte == 10 {
            return offset;
        }
    }
    offset
}

// Keep a saved comparison before an intervening write and checked operation.
pub fn comparison_order(mut value: u32) -> u32 {
    let saved = value == 0;
    value += 1;
    if saved { value } else { 0 }
}

// Inlining into the false-only branch must negate the whole comparison.
pub fn false_only(mut value: u32) -> u32 {
    if value == 0 {
    } else {
        value += 1;
    }
    value
}
