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

pub struct Signed {
    pub x: i32,
}
pub fn signed(n: Result<Signed, u32>) -> i32 {
    match n {
        Ok(p) => p.x,
        Err(_) => 0,
    }
}
pub fn signed_error(n: Result<u32, Signed>) -> i32 {
    match n {
        Ok(_) => 0,
        Err(p) => p.x,
    }
}

#[cfg(native_oracle)]
fn main() {
    for x in [i32::MIN, -1, 0, 1, i32::MAX] {
        println!(
            "[{x},{},{},{},{}]",
            signed(Ok(Signed { x })),
            signed(Err(9)),
            signed_error(Ok(9)),
            signed_error(Err(Signed { x }))
        );
    }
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
