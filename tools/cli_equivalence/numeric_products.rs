pub struct Point {
    pub x: f64,
    pub y: i32,
}
pub fn read(v: &Point) -> i32 {
    v.y
}
pub fn floating(v: &Point) -> f64 {
    v.x
}
pub fn point(v: Point) -> f64 {
    v.x + v.y as f64
}
pub fn difference(v: &Point) -> f64 {
    v.y as f64 - v.x
}
pub fn double(v: &Point) -> i32 {
    v.y + v.y
}

#[cfg(native_oracle)]
fn main() {
    for x in [
        0.0_f64,
        -0.0,
        1.25,
        -16.25,
        f64::MIN_POSITIVE,
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ] {
        for y in [i32::MIN, i32::MAX, -42, 0, 42] {
            let v = Point { x, y };
            println!(
                "[\"{}\",{},{},\"{}\",\"{}\",\"{}\",{:?}]",
                x.to_bits(),
                y,
                read(&v),
                floating(&v).to_bits(),
                difference(&v).to_bits(),
                point(v).to_bits(),
                y.checked_add(y)
                    .map(|_| double(&Point { x, y }))
                    .into_iter()
                    .collect::<Vec<_>>()
            );
        }
    }
}
