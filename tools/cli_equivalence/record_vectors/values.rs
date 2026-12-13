pub struct Sample {
    pub tag: u32,
    pub active: bool,
}

pub fn tags(x: Vec<Sample>) -> u32 {
    x[0].tag
}

pub fn active(x: Vec<Sample>) -> bool {
    x[1].active
}

pub fn add(x: &mut Vec<Sample>, n: u32) {
    x.push(Sample {
        tag: n,
        active: false,
    })
}

pub fn add_flag(x: &mut Vec<Sample>, b: bool) {
    x.push(Sample { tag: 17, active: b })
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 2, 17, 1 << 31, u32::MAX] {
        for b in [true, false] {
            let rows = || {
                let mut x = Vec::new();
                add(&mut x, n);
                add_flag(&mut x, b);
                x
            };
            let x = rows();
            println!(
                "{n} {b} {} {} {} {} {} {}",
                tags(rows()),
                active(rows()),
                x[0].tag,
                x[0].active,
                x[1].tag,
                x[1].active
            );
        }
    }
}
