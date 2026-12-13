// The public short-circuit case in the compiler inventory and an independent
// mixed-field case. Neither exposes a mutable reference or an owned snapshot.
pub struct Flags {
    pub a: bool,
    pub b: bool,
}
pub fn both(v: &Flags) -> bool {
    v.a && v.b
}

pub struct Row {
    pub enabled: bool,
    pub count: u32,
}
pub fn value(v: &Row) -> u32 {
    if v.enabled { v.count } else { 0 }
}

pub struct Pixel {
    pub x: i32,
    pub y: bool,
}
pub fn read(v: &Pixel) -> i32 {
    v.x
}
pub struct Pair {
    pub first: i32,
    pub second: i32,
}
pub fn second(v: &Pair) -> i32 {
    v.second
}
pub fn write(v: &mut Pixel, n: i32) {
    v.x = n;
}
pub fn cast(n: i32) -> u32 {
    n as u32
}
pub fn sum(v: &Pair) -> i32 {
    v.first + v.second
}

#[cfg(native_oracle)]
fn main() {
    for x in [i32::MIN, -100, -1, 0, 1, 255, i32::MAX] {
        println!("read {x} true {}", read(&Pixel { x, y: true }));
        println!(
            "second {x} {} {}",
            !x,
            second(&Pair {
                first: x,
                second: !x
            })
        );
    }
    for a in [false, true] {
        for b in [false, true] {
            println!("both {a} {b} {}", both(&Flags { a, b }));
        }
        for count in [0, 1, 42, i32::MAX as u32, 1 << 31, u32::MAX] {
            println!("value {a} {count} {}", value(&Row { enabled: a, count }));
        }
    }
}
