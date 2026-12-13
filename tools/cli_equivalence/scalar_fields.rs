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

pub fn read_tag(dst: &mut Sample, src: &Sample) {
    dst.tag = src.tag;
}
pub fn read_flag(dst: &mut Sample, src: &Sample) {
    dst.active = src.active;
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
                let src = Sample {
                    tag: !tag,
                    active: b,
                };
                let mut a = fresh();
                let mut c = fresh();
                read_tag(&mut a, &src);
                read_flag(&mut c, &src);
                println!(
                    "[{tag},{active},{b},{},{},{},{result},{},{},{},{},{},{},{},{},{}]",
                    x.tag,
                    x.active,
                    y.tag,
                    y.active,
                    z.tag,
                    z.active,
                    t.tag,
                    t.active,
                    a.tag,
                    a.active,
                    c.tag,
                    c.active
                );
            }
        }
    }
}
