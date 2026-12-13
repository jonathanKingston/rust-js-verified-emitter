// Straight-line copies can select a scalar more than once. Receiver
// mutations are observable after each push, including on a later failure.
pub fn append(v: &mut Vec<u32>, x: u32, y: u32) {
    v.push(x);
    v.push(y)
}

pub fn reorder(v: &mut Vec<u32>, x: u32, y: u32) {
    v.push(y);
    v.push(x);
    v.push(y);
}

pub fn repeat(v: &mut Vec<bool>, x: bool) {
    v.push(x);
    v.push(x)
}

pub fn four(v: &mut Vec<u32>, a: u32, b: u32, c: u32) {
    v.push(b);
    v.push(c);
    v.push(a);
    v.push(c)
}

#[cfg(native_oracle)]
fn main() {
    for x in [0u32, 1, 89, u32::MAX] {
        for y in [1u32, 75, u32::MAX] {
            let z = x.wrapping_add(y);
            let mut a = vec![z];
            let mut b = vec![x];
            let mut c = vec![];
            let mut d = vec![y];
            append(&mut a, x, y);
            reorder(&mut b, x, y);
            repeat(&mut c, x != 0);
            four(&mut d, x, y, z);
            println!("[{x},{y},{z},{a:?},{b:?},{c:?},{d:?}]");
        }
    }
}
