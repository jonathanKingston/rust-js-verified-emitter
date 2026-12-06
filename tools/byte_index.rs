pub fn read_byte(chunk: &[u8], offset: u32) -> u32 {
    chunk[offset as usize] as u32
}
