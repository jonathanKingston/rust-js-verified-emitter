pub struct Input {
    pub x: i32,
    pub flag: bool,
}
pub fn scale(p: &Input) -> i32 {
    p.x * 2
}
pub fn reverse(p: &Input) -> i32 {
    -3 * p.x
}
pub fn increment(p: &Input) -> i32 {
    p.x + 1
}
pub fn invert(p: &Input) -> bool {
    !p.flag
}

#[cfg(native_oracle)]
fn main() {
    for x in [
        i32::MIN,
        -1073741825,
        -1073741824,
        -715827883,
        -715827882,
        -1,
        0,
        1,
        715827882,
        715827883,
        1073741823,
        1073741824,
        i32::MAX - 1,
        i32::MAX,
    ] {
        for flag in [false, true] {
            let v = Input { x, flag };
            let eval = |expected: Option<i32>, op: fn(&Input) -> i32| {
                if let Some(n) = expected {
                    assert_eq!(op(&v), n);
                }
                expected.into_iter().collect::<Vec<_>>()
            };
            println!(
                "[{x},{flag},{:?},{:?},{:?},{}]",
                eval(x.checked_mul(2), scale),
                eval(x.checked_mul(-3), reverse),
                eval(x.checked_add(1), increment),
                invert(&v)
            );
        }
    }
}
