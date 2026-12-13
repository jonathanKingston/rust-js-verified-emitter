pub fn select(v: Result<f64, u32>, fallback: f64) -> f64 {
    match v {
        Ok(x) => x,
        Err(_) => fallback,
    }
}

pub fn recover(v: Result<u32, f64>, fallback: f64) -> f64 {
    match v {
        Ok(_) => fallback,
        Err(x) => x,
    }
}

#[cfg(native_oracle)]
fn main() {
    let values = [
        0.0,
        -0.0,
        f64::from_bits(1),
        -7.5,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0042),
    ];
    for x in values {
        for y in values {
            for n in [
                x,
                y,
                select(Ok(x), y),
                select(Err(7), y),
                recover(Ok(7), y),
                recover(Err(x), y),
            ] {
                print!("{:016x} ", n.to_bits());
            }
            println!();
        }
    }
}
