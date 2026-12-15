pub fn check(x: Result<(), u32>) -> u32 {
    match x {
        Ok(()) => 1,
        Err(n) => n,
    }
}
pub fn recover(x: Result<(), bool>, fallback: bool) -> bool {
    match x {
        Ok(()) => fallback,
        Err(b) => b,
    }
}
pub fn flag(x: Result<u32, bool>, k: u32) -> u32 {
    match x {
        Ok(n) => n + k,
        Err(_) => k,
    }
}
pub fn select(x: Result<(), bool>, a: u32, b: u32) -> u32 {
    match x {
        Ok(()) => a,
        Err(_) => b,
    }
}
pub fn make(x: bool) -> Result<(), u32> {
    if x { Ok(()) } else { Err(3) }
}
#[cfg(denied)]
pub fn denied(x: Result<bool, ()>) -> bool {
    match x {
        Ok(b) => b,
        Err(()) => false,
    }
}
#[cfg(any(native_oracle, bare_errors))]
pub fn invert(x: bool) -> Result<bool, ()> {
    if x { Err(()) } else { Ok(false) }
}
#[cfg(any(native_oracle, bare_errors))]
pub fn mark(x: bool) -> Result<(), ()> {
    if x { Ok(()) } else { Err(()) }
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for v in [0, 1, 17, u32::MAX] {
        for k in [0, 2, u32::MAX] {
            for b in [false, true] {
                let sum = std::panic::catch_unwind(|| flag(Ok(v), k))
                    .map_or_else(|_| "null".to_owned(), |n| n.to_string());
                let made = match make(b) {
                    Ok(()) => "null".to_owned(),
                    Err(n) => n.to_string(),
                };
                let inv = match invert(b) {
                    Ok(x) => x.to_string(),
                    Err(()) => "null".to_owned(),
                };
                println!(
                    "[{v},{k},{b},{},{},{},{},{sum},{},{},{},{made},{inv},{}]",
                    check(Ok(())),
                    check(Err(v)),
                    recover(Ok(()), b),
                    recover(Err(!b), b),
                    flag(Err(b), k),
                    select(Ok(()), v, k),
                    select(Err(b), v, k),
                    mark(b).is_ok()
                );
            }
        }
    }
}
