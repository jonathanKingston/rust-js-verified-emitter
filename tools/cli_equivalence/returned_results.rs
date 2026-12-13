pub fn flip(n: Result<u32, bool>) -> Result<bool, u32> {
    match n {
        Ok(x) => Err(x),
        Err(b) => Ok(b),
    }
}
pub fn reverse(n: Result<bool, u32>) -> Result<u32, bool> {
    match n {
        Ok(b) => Err(b),
        Err(x) => Ok(x),
    }
}
pub fn recover(n: Result<u32, bool>, fallback: u32) -> Result<u32, u32> {
    match n {
        Ok(x) => Ok(x),
        Err(_) => Err(fallback),
    }
}
#[cfg(native_oracle)]
fn main() {
    fn show<T: std::fmt::Display, E: std::fmt::Display>(r: Result<T, E>) -> String {
        match r {
            Ok(x) => format!("{{\"ok\":{x}}}"),
            Err(x) => format!("{{\"err\":{x}}}"),
        }
    }
    for x in [0, 1, 2, 3, 4, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [true, false] {
            for y in [0, 17, u32::MAX] {
                println!(
                    "[{x},{b},{y},{},{},{},{},{},{}]",
                    show(flip(Ok(x))),
                    show(flip(Err(b))),
                    show(reverse(Ok(b))),
                    show(reverse(Err(x))),
                    show(recover(Ok(x), y)),
                    show(recover(Err(b), y))
                );
            }
        }
    }
}
