// `u8` exports, comparisons and casts in the default emitter.

pub fn id_u8(value: u8) -> u8 {
    value
}

pub fn widen_u8(value: u8) -> u32 {
    value as u32
}

pub fn narrow_u32(value: u32) -> u8 {
    value as u8
}

pub fn less_u8(left: u8, right: u8) -> bool {
    left < right
}

pub fn at_most_u8(left: u8, right: u8) -> bool {
    left <= right
}

pub fn same_u8(left: u8, right: u8) -> bool {
    left == right
}

pub fn larger_u8(left: u8, right: u8) -> u8 {
    if left > right { left } else { right }
}
