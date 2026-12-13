pub struct Sample {
    pub tag: u32,
    pub active: bool,
}
pub fn opt(x: Option<Sample>) -> u32 {
    match x {
        Some(a) => a.tag,
        None => 3,
    }
}
pub fn enabled(x: Option<Sample>) -> bool {
    match x {
        Some(a) => a.active,
        None => false,
    }
}
pub fn build(x: u32, b: bool) -> Option<Sample> {
    if b {
        Some(Sample { tag: x, active: b })
    } else {
        None
    }
}

#[cfg(native_oracle)]
fn main() {
    for x in [0, 1, 3, i32::MAX as u32, 1 << 31, u32::MAX] {
        for b in [true, false] {
            let row = || Some(Sample { tag: x, active: b });
            println!(
                "{x} {b} {} {} {} {} {}",
                opt(row()),
                enabled(row()),
                build(x, b).is_some(),
                opt(build(x, b)),
                enabled(build(x, b))
            );
        }
    }
}
