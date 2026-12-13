pub struct Point {
    pub x: u32,
    pub active: bool,
}
pub fn point(n: Result<Point, bool>) -> u32 {
    match n {
        Ok(p) => p.x,
        Err(_) => 0,
    }
}
pub fn failed(n: Result<u32, Point>) -> bool {
    match n {
        Ok(_) => false,
        Err(p) => p.active,
    }
}

#[cfg(native_oracle)]
fn main() {
    for x in [0, 1, 2, 17, 1 << 31, u32::MAX] {
        for active in [false, true] {
            let p = || Point { x, active };
            println!(
                "[{x},{active},{},{},{},{}]",
                point(Ok(p())),
                point(Err(active)),
                failed(Ok(x)),
                failed(Err(p()))
            );
        }
    }
}
