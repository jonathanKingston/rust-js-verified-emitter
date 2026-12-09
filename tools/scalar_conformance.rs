pub fn chain(a: u32, b: u32) -> u32 {
    let x = a + 1;
    let y = b - 1;
    x + y
}
pub fn shared_join(a: u32, b: u32, flag: bool) -> u32 {
    let selected = if flag { a + b } else { a - b };
    let adjusted = selected + 2;
    adjusted - b
}
pub fn unused_check(a: u32) -> u32 {
    let _unused = a + 1;
    42
}
pub fn lazy_and(left: bool, value: u32) -> bool {
    left && value + 1 > 0
}
pub fn lazy_or(left: bool, value: u32) -> bool {
    left || value + 1 > 0
}
pub fn equal_u32(a: u32, b: u32) -> bool {
    a == b
}
pub fn different_u32(a: u32, b: u32) -> bool {
    a != b
}
pub fn equal_bool(a: bool, b: bool) -> bool {
    a == b
}
pub fn different_bool(a: bool, b: bool) -> bool {
    a != b
}
pub fn negate(value: bool) -> bool {
    !value
}
pub fn copied(a: u32, flag: bool) -> bool {
    let first = a == 7;
    let second = !flag;
    first == second
}
pub fn explicit_trap(value: u32, trap: bool) -> u32 {
    if trap {
        panic!("scalar trap");
    }
    value
}
