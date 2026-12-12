// A second nominal source, length and payload for private fixed array lookup.
pub fn palette(slot: u32) -> u32 {
    [4_294_967_295, 0, 4_000_000_001, 23][slot as usize]
}
