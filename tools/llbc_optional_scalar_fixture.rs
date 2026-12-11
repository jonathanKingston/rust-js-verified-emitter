fn load(present: bool, value: u32) -> Option<u32> {
    if present { Some(value) } else { None }
}
pub fn read(present: bool, value: u32) -> u32 {
    match load(present, value) {
        Some(found) => found,
        None => 23,
    }
}
pub fn wrap(present: bool, value: u32) -> Option<u32> {
    load(present, value)
}
pub fn either(left: bool, right: bool) -> Option<bool> {
    if left { Some(right) } else { None }
}
