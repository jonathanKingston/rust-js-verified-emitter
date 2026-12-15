pub struct Entry {
    pub tag: u32,
    pub active: bool,
}

pub fn at(v: &Vec<u32>, i: u32) -> u32 {
    v[i as usize]
}
pub fn step(v: u32) -> u32 {
    v + 1
}
pub fn label(s: &str) -> &str {
    s.trim()
}
pub fn value(v: Result<u32, bool>, k: u32) -> u32 {
    match v {
        Ok(n) => n + k,
        Err(_) => k,
    }
}
pub fn append(v: &mut Vec<bool>, b: bool) {
    v.push(b)
}
pub fn read(v: Option<Entry>) -> u32 {
    match v {
        Some(row) => row.tag,
        None => 3,
    }
}
pub fn make(n: u32, active: bool) -> Option<Entry> {
    if active {
        Some(Entry { tag: n, active })
    } else {
        None
    }
}
pub fn words(x: u32, y: u32) -> Vec<u32> {
    let mut a = Vec::new();
    a.push(x);
    a.push(y);
    a
}

#[cfg(native_oracle)]
fn main() {
    for x in [0, 1, 2, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe] {
        for b in [false, true] {
            let mut v = vec![false];
            append(&mut v, b);
            let a = words(x, x + 1);
            let s = if b { "\u{2003}🙂ß\n" } else { " a " };
            let arg = if b { Ok(x) } else { Err(false) };
            println!(
                "{x} {b} {} {} {} {} {} {}",
                at(&a, b as u32),
                step(x),
                label(s),
                value(arg, 1),
                v[1],
                read(make(x, b))
            );
        }
    }
}
