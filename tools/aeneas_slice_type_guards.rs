//! Actual Rust type-admission fixture; no scanner rewrite or parity claim.
pub struct Datum {
    pub n: u32,
}
pub fn record(value: u32) -> Datum {
    Datum { n: value }
}
pub fn byte(value: u8) -> u8 {
    value
}
pub fn word(value: u32) -> u32 {
    value
}
pub fn boolean(value: bool) -> bool {
    value
}
pub fn unit() {}
pub fn bytes(_value: &[u8]) -> u32 {
    0
}
pub fn bad_word_slice(_value: &[u32]) -> u32 {
    0
}
pub fn bad_bool_slice(_value: &[bool]) -> u32 {
    0
}
