// Keep &Vec here. This tests the real Vec implementation of Index.
pub fn lookup(v: Vec<u32>, i: u32) -> u32 {
    v[i as usize]
}

pub fn at(v: &Vec<u32>, i: u32) -> u32 {
    v[i as usize]
}

pub fn shared(v: &Vec<u32>) -> u32 {
    v[0]
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in 0..6 {
        let v: Vec<_> = (0..n).map(|i| u32::MAX - i).collect();
        for i in [0, 1, 2, 5, 0x8000_0000, u32::MAX] {
            let show = |x: std::thread::Result<u32>| {
                x.map_or_else(|_| "null".to_string(), |n| n.to_string())
            };
            let a = std::panic::catch_unwind(|| lookup(v.clone(), i));
            let b = std::panic::catch_unwind(|| at(&v, i));
            let c = std::panic::catch_unwind(|| shared(&v));
            println!("[{v:?},{i},{},{},{}]", show(a), show(b), show(c));
        }
    }
}
