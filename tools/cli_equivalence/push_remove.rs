// Each receiver loan ends before the next method begins.
pub fn update(v: &mut Vec<u32>, x: u32) -> u32 {
    v.push(x);
    v.remove(0)
}

pub fn multiple(v: &mut Vec<u32>, x: u32, y: u32) -> u32 {
    v.push(y);
    v.push(x);
    v.push(y);
    v.remove(2)
}

pub fn flag(v: &mut Vec<bool>, x: bool) -> bool {
    v.push(x);
    v.remove(1)
}

pub fn number(v: &mut Vec<i32>, x: i32) -> i32 {
    v.push(x);
    v.remove(0)
}

pub fn real(v: &mut Vec<f64>, x: f64) -> f64 {
    v.push(x);
    v.remove(0)
}

#[cfg(native_oracle)]
fn main() {
    for x in [0u32, 1, 89, u32::MAX] {
        for y in [1u32, 75, u32::MAX] {
            let mut a = vec![y];
            let mut b = vec![x, y];
            let mut c = vec![false];
            let mut d = vec![i32::MIN];
            let mut e = vec![1.5];
            let p = update(&mut a, x);
            let q = multiple(&mut b, x, y);
            let r = flag(&mut c, x != 0);
            let s = number(&mut d, x as i32);
            let t = real(&mut e, x as f64 + 0.5);
            println!("[{x},{y},{p},{a:?},{q},{b:?},{r},{c:?},{s},{d:?},{t},{e:?}]");
        }
    }
}
