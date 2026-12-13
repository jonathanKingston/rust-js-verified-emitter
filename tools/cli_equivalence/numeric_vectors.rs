// Rust sources are extracted unchanged on both profiles. The native witness
// uses bit strings for f64 so JSON cannot erase NaN or the sign of zero.
pub fn signed_read(v: &Vec<i32>, i: u32) -> i32 {
    v[i as usize]
}
pub fn signed_first(v: Vec<i32>) -> i32 {
    v[0]
}
pub fn signed_put(v: &mut Vec<i32>, n: i32) {
    v.push(n)
}
pub fn signed_take(v: &mut Vec<i32>) -> i32 {
    v.remove(0)
}
pub fn signed_pack(mut v: Vec<i32>, n: i32) -> Vec<i32> {
    v.push(n);
    v
}
pub fn signed_pass(v: Vec<i32>) -> Vec<i32> {
    v
}

pub fn real_read(v: &Vec<f64>, i: u32) -> f64 {
    v[i as usize]
}
pub fn real_first(v: Vec<f64>) -> f64 {
    v[0]
}
pub fn real_put(v: &mut Vec<f64>, n: f64) {
    v.push(n)
}
pub fn real_take(v: &mut Vec<f64>) -> f64 {
    v.remove(0)
}
pub fn real_pack(mut v: Vec<f64>, n: f64) -> Vec<f64> {
    v.push(n);
    v
}
pub fn real_pass(v: Vec<f64>) -> Vec<f64> {
    v
}

#[cfg(native_oracle)]
fn main() {
    for (i, x) in [i32::MIN, -4, 0, 1, i32::MAX].into_iter().enumerate() {
        let mut v = vec![17, x];
        let read = signed_read(&v, 1);
        let first = signed_first(v.clone());
        signed_put(&mut v, x);
        let removed = signed_take(&mut v);
        let packed = signed_pack(signed_pass(v), x);
        println!(r#"["signed",{i},{x},{read},{first},{removed},{packed:?}]"#);
    }
    for (i, x) in [
        f64::NEG_INFINITY,
        -4.25,
        -0.0,
        0.0,
        f64::from_bits(1),
        f64::MAX,
        f64::INFINITY,
        f64::NAN,
    ]
    .into_iter()
    .enumerate()
    {
        let mut v = vec![-0.0, x];
        let bits = |n: f64| format!("{:016x}", n.to_bits());
        let read = real_read(&v, 1);
        let first = real_first(v.clone());
        real_put(&mut v, x);
        let removed = real_take(&mut v);
        let packed: Vec<_> = real_pack(real_pass(v), x).into_iter().map(bits).collect();
        println!(
            r#"["real",{i},{:?},{:?},{:?},{:?},{packed:?}]"#,
            bits(x),
            bits(read),
            bits(first),
            bits(removed)
        );
    }
}
