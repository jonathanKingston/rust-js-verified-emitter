//! Prepared source controls, not yet extracted or executed on this checkpoint.
pub fn boundary(value: u8) -> u8 {
    match value {
        0 | 255 => 10,
        _ => 20,
    }
}
pub fn local_state(mut value: u8, mut count: u32) -> u8 {
    while count > 0 {
        value = match value {
            0 | 255 => 1,
            _ => 0,
        };
        count -= 1;
    }
    value
}
