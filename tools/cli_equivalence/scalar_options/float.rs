pub fn read_f(n: Option<f64>) -> f64 {
    match n {
        Some(x) => x,
        None => 0.5,
    }
}
pub fn has_f(n: Option<f64>) -> bool {
    match n {
        Some(_) => true,
        None => false,
    }
}
pub fn make_f(x: f64, enabled: bool) -> Option<f64> {
    if enabled { Some(x) } else { None }
}

#[cfg(native_oracle)]
fn main() {
    for bits in [
        0,
        1,
        (-0.0f64).to_bits(),
        (-1.25f64).to_bits(),
        f64::MIN_POSITIVE.to_bits(),
        f64::MAX.to_bits(),
        f64::MIN.to_bits(),
        (9007199254740992.0f64).to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        0x7ff8_0000_0000_002a,
    ] {
        let x = f64::from_bits(bits);
        for enabled in [false, true] {
            let y = make_f(x, enabled);
            let item = y
                .map(|v| v.to_bits().to_string())
                .unwrap_or_else(|| "none".into());
            println!(
                "{bits} {enabled} {item} {} {}",
                read_f(y).to_bits(),
                has_f(y)
            );
        }
    }
}
