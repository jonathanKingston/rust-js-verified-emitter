pub struct Pixel {
    pub x: i32,
}
pub struct Point {
    pub x: f64,
}

pub fn set(v: &mut Pixel, k: i32) {
    v.x = k;
}

pub fn store_read(v: &mut Pixel, k: i32) -> i32 {
    v.x = k;
    v.x
}

pub fn move_x(v: &mut Point, d: f64) -> f64 {
    v.x += d;
    v.x
}

pub fn replace(v: &mut Point, d: f64) {
    v.x = d;
}

#[cfg(native_oracle)]
fn main() {
    for signed in [i32::MIN, -27, 0, 3, i32::MAX] {
        for x in [
            -0.0_f64,
            0.0,
            -0.25,
            f64::MIN_POSITIVE,
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ] {
            for d in [-0.0_f64, 3.75, -0.25, f64::MAX, f64::NEG_INFINITY, f64::NAN] {
                let mut p = Pixel { x: 0 };
                set(&mut p, signed);
                let a = p.x;
                let b = store_read(&mut p, signed);
                let mut q = Point { x };
                let result = move_x(&mut q, d);
                let stored = q.x;
                replace(&mut q, d);
                println!(
                    "[{signed},{a},{b},\"{}\",\"{}\",\"{}\",\"{}\",\"{}\"]",
                    x.to_bits(),
                    d.to_bits(),
                    result.to_bits(),
                    stored.to_bits(),
                    q.x.to_bits()
                );
            }
        }
    }
}
