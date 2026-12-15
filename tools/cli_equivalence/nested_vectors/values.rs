pub fn nested(v: Vec<Vec<u32>>) -> u32 {
    v[0][0]
}

pub fn inner(v: Vec<Vec<u32>>) -> u32 {
    v[1][2]
}

pub fn flag(v: Vec<Vec<bool>>) -> bool {
    v[0][1]
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 7, 17, 1 << 31, u32::MAX] {
        for b in [true, false] {
            let rows = || vec![vec![n], vec![14, 5, n.wrapping_add(1)]];
            println!(
                "{n} {b} {} {} {}",
                nested(rows()),
                inner(rows()),
                flag(vec![vec![!b, b]])
            );
        }
    }
}
