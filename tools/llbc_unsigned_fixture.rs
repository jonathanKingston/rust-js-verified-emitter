//! Source-backed LLBC fixture, freshly extracted separately for host and wasm32.
//! No arrays/references/storage or additional unsigned arithmetic are exercised.
pub fn byte(value: u8) -> u8 {
    value
}
pub fn size(value: usize) -> usize {
    value
}
pub fn widen_byte(value: u8) -> usize {
    value as usize
}
pub fn widen_word(value: u32) -> usize {
    value as usize
}
pub fn narrow_byte(value: usize) -> u8 {
    value as u8
}
pub fn narrow_word(value: usize) -> u32 {
    value as u32
}
pub fn byte_word(value: u8) -> u32 {
    value as u32
}
pub fn word_byte(value: u32) -> u8 {
    value as u8
}
#[cfg(target_pointer_width = "64")]
pub fn full_width() -> usize {
    18446744073709551615usize
}
#[cfg(target_pointer_width = "32")]
pub fn full_width() -> usize {
    4294967295usize
}
pub fn eq_size(a: usize, b: usize) -> bool {
    a == b
}
pub fn ne_size(a: usize, b: usize) -> bool {
    a != b
}
pub fn lt_size(a: usize, b: usize) -> bool {
    a < b
}
pub fn le_size(a: usize, b: usize) -> bool {
    a <= b
}
pub fn gt_size(a: usize, b: usize) -> bool {
    a > b
}
pub fn ge_size(a: usize, b: usize) -> bool {
    a >= b
}
pub fn select(a: usize, b: usize, first: bool) -> usize {
    if first { a } else { b }
}
fn helper(value: usize) -> usize {
    value
}
pub fn called(value: usize) -> usize {
    helper(value)
}
pub struct Snapshot {
    pub byte: u8,
    pub size: usize,
    pub low: u32,
}
pub fn snapshot(value: usize, byte: u8) -> Snapshot {
    let mut result = Snapshot {
        byte: 0,
        size: value,
        low: value as u32,
    };
    result.byte = byte;
    result
}
pub fn rotate(mut count: u32, mut a: usize, mut b: usize) -> usize {
    while count > 0 {
        let saved = a;
        a = b;
        b = saved;
        count -= 1;
    }
    a
}
