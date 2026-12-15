pub fn wrap(x: Option<u32>) -> Result<u32, bool> {
    match x {
        Some(n) => Ok(n),
        None => Err(false),
    }
}
pub fn reject(x: Option<bool>, fallback: u32) -> Result<u32, bool> {
    match x {
        Some(v) => Err(v),
        None => Ok(fallback),
    }
}
pub fn presence(x: Option<u32>) -> Result<bool, u32> {
    match x {
        Some(_) => Ok(false),
        None => Err(0),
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
            println!(
                "[{x},{b},{},{},{},{},{},{}]",
                show(wrap(Some(x))),
                show(wrap(None)),
                show(reject(Some(b), x)),
                show(reject(None, x)),
                show(presence(Some(x))),
                show(presence(None))
            );
        }
    }
}
