pub fn signed(n: Result<i32, u32>) -> i32 {
    match n {
        Ok(x) => x,
        Err(_) => -1,
    }
}
pub fn negative(n: Result<bool, i32>) -> i32 {
    match n {
        Ok(_) => -2147483648,
        Err(x) => x,
    }
}
pub fn both(n: Result<i32, i32>) -> i32 {
    match n {
        Ok(x) => x,
        Err(x) => x,
    }
}
pub fn fallback(n: Result<i32, bool>, other: i32) -> i32 {
    match n {
        Ok(x) => x,
        Err(_) => other,
    }
}
#[cfg(native_oracle)]
fn main() {
    for x in [i32::MIN, -2147483647, -5, -1, 0, 1, 5, i32::MAX] {
        for y in [i32::MIN, -17, 0, i32::MAX] {
            println!(
                "[{x},{y},{},{},{},{},{},{},{},{}]",
                signed(Ok(x)),
                signed(Err(7)),
                negative(Ok(true)),
                negative(Err(x)),
                both(Ok(x)),
                both(Err(x)),
                fallback(Ok(x), y),
                fallback(Err(false), y)
            );
        }
    }
}
