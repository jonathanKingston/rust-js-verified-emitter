//! Handwritten control for P's existing public u32 ABI and private byte match.
pub fn bridge(value: u32) -> u32 {
    let byte = if value == 0 {
        0u8
    } else if value == 255 {
        255u8
    } else {
        1u8
    };
    match byte {
        0 => 255,
        255 => 0,
        _ => value,
    }
}
