pub fn signed(a: i32, b: i32) -> Vec<i32> {
    let mut out = Vec::new();
    out.push(b);
    out.push(a);
    out.push(b);
    out
}

pub fn floating(a: f64, b: f64) -> Vec<f64> {
    let mut out = Vec::new();
    out.push(b);
    out.push(a);
    out.push(b);
    out
}

#[cfg(native_oracle)]
fn main() {
    for a in [i32::MIN, -1, 0, 1, i32::MAX] {
        for b in [i32::MIN, -1, 0, 1, i32::MAX] {
            println!("[{a},{b},{:?}]", signed(a, b));
        }
    }
    let values = [
        -0.0,
        0.0,
        f64::from_bits(1),
        f64::MAX,
        -2.5,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0042),
    ];
    for a in values {
        for b in values {
            for x in [a, b].into_iter().chain(floating(a, b)) {
                print!("{:016x} ", x.to_bits());
            }
            println!();
        }
    }
}
