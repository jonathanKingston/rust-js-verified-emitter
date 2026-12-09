fn subtract(a: u32, b: u32) -> u32 {
    a - b
}
fn checked_unit(n: u32) {
    let _ = n + 1;
}
fn consume(_: (), n: u32) -> u32 {
    n
}
pub fn calculate(a: u32, b: u32) -> u32 {
    let n = subtract(b, a);
    consume(checked_unit(n), n)
}
pub fn triangular(n: u32) -> u32 {
    if n == 0 { 0 } else { triangular(n - 1) + n }
}
pub fn even(n: u32) -> bool {
    if n == 0 { true } else { odd(n - 1) }
}
pub fn odd(n: u32) -> bool {
    if n == 0 { false } else { even(n - 1) }
}
