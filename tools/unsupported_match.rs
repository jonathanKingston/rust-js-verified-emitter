pub fn signed_match(mode: i64) -> u32 {
    match mode {
        -1 => 1,
        0 => 2,
        _ => 3,
    }
}
