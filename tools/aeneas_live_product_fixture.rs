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

#[cfg(native_oracle)]
fn main() {
    for a in [false, true] {
        for b in [false, true] {
            println!("both {a} {b} {}", both(&Flags { a, b }));
        }
        for count in [0, 1, 42, i32::MAX as u32, 1 << 31, u32::MAX] {
            println!("value {a} {count} {}", value(&Row { enabled: a, count }));
        }
    }
}
