// Refused: a generic function has no single JS signature to export.
pub fn identity<T>(value: T) -> T {
    value
}

pub fn keep(value: u32) -> u32 {
    identity(value)
}
