pub fn copy(a: f32) -> f32 {
    let x = a;
    x
}
pub fn add(a: f32, b: f32) -> f32 {
    a + b
}
pub fn sub(a: f32, b: f32) -> f32 {
    a - b
}
pub fn mul(a: f32, b: f32) -> f32 {
    a * b
}
pub fn div(a: f32, b: f32) -> f32 {
    a / b
}
pub fn rem(a: f32, b: f32) -> f32 {
    a % b
}
pub fn neg(a: f32) -> f32 {
    -a
}
pub fn nonexact(a: f32, b: f32) -> f32 {
    (a + b) - a
}
pub fn literal(a: f32) -> f32 {
    a + 0.1f32
}
pub fn widen(a: f32) -> f64 {
    a as f64
}
pub fn narrow(a: f64) -> f32 {
    a as f32
}
