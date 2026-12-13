pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn flip(x: &mut Sample) {
    x.active = !x.active;
}
pub fn toggle(x: &mut Sample, b: bool) -> bool {
    x.active = b;
    x.active
}
pub fn inc(x: &mut Sample) {
    x.tag = x.tag.wrapping_add(1);
}
pub fn replace(x: &mut Sample, b: bool) {
    x.active = b;
}

#[cfg(native_oracle)]
fn main() {
    for tag in [0, 1, 1 << 31, u32::MAX - 1, u32::MAX] {
        for active in [false, true] {
            for b in [false, true] {
                let fresh = || Sample { tag, active };
                let mut x = fresh();
                flip(&mut x);
                let mut y = fresh();
                let result = toggle(&mut y, b);
                let mut z = fresh();
                inc(&mut z);
                let mut t = fresh();
                replace(&mut t, b);
                println!(
                    "[{tag},{active},{b},{},{},{},{result},{},{},{},{},{}]",
                    x.tag, x.active, y.tag, y.active, z.tag, z.active, t.tag, t.active
                );
            }
        }
    }
}
