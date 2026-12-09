// Fresh-source fixture for the shared LLBC path once integration is complete.
// Private local arrays only; all public parameters/results are primitive scalars.
pub fn byte_at(index: usize, first: u8) -> u8 {
    [first, 251u8][index]
}
pub fn word_at(index: usize, first: u32) -> u32 {
    [first, 4_294_967_295u32][index]
}
#[cfg(target_pointer_width = "64")]
pub fn size_at(index: usize, first: usize) -> usize {
    [first, 18_446_744_073_709_551_615usize][index]
}
#[cfg(target_pointer_width = "32")]
pub fn size_at(index: usize, first: usize) -> usize {
    [first, 4_294_967_295usize][index]
}
pub fn four_at(index: usize) -> u32 {
    [7u32, 11u32, 19u32, 23u32][index]
}
pub fn singleton_at(index: usize) -> u8 {
    [17u8][index]
}
pub fn empty_at(index: usize) -> u8 {
    let values: [u8; 0] = [];
    values[index]
}
pub fn cast_index(index: u32) -> u32 {
    [29u32, 31u32][index as usize]
}
pub fn unused_read(index: usize) -> u32 {
    let _read = [7u32, 11u32][index];
    41
}
pub fn before_checked(index: usize, value: u32) -> u32 {
    let read = [7u32, 11u32][index];
    read + value
}
pub fn after_checked(index: usize, value: u32) -> u32 {
    let sum = value + 1;
    let read = [7u32, 11u32][index];
    sum + read
}
