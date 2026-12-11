//! Separate genuine wasm32 Rust control, not handbuilt-Core output or native32.
#[path = "llbc_unsigned_fixture.rs"]
mod fixture;
macro_rules! export {($name:ident($($arg:ident:$ty:ty),*) -> $result:ty)=>{
 #[unsafe(no_mangle)] pub extern "C" fn $name($($arg:$ty),*)->$result {fixture::$name($($arg),*)}
};}
export!(byte(value: u8) -> u8);
export!(size(value: usize) -> usize);
export!(widen_byte(value: u8) -> usize);
export!(widen_word(value: u32) -> usize);
export!(narrow_byte(value: usize) -> u8);
export!(narrow_word(value: usize) -> u32);
export!(byte_word(value: u8) -> u32);
export!(word_byte(value: u32) -> u8);
export!(full_width()->usize);
export!(eq_size(a: usize, b: usize) -> bool);
export!(ne_size(a: usize, b: usize) -> bool);
export!(lt_size(a: usize, b: usize) -> bool);
export!(le_size(a: usize, b: usize) -> bool);
export!(gt_size(a: usize, b: usize) -> bool);
export!(ge_size(a: usize, b: usize) -> bool);
export!(select(a: usize, b: usize, first: bool) -> usize);
export!(called(value: usize) -> usize);
export!(rotate(count: u32, a: usize, b: usize) -> usize);
// Structured return ABI is separate; compare its observable scalar fields.
#[unsafe(no_mangle)]
pub extern "C" fn snapshot_byte(value: usize, byte: u8) -> u8 {
    fixture::snapshot(value, byte).byte
}
#[unsafe(no_mangle)]
pub extern "C" fn snapshot_size(value: usize, byte: u8) -> usize {
    fixture::snapshot(value, byte).size
}
#[unsafe(no_mangle)]
pub extern "C" fn snapshot_low(value: usize, byte: u8) -> u32 {
    fixture::snapshot(value, byte).low
}
