pub fn after(v: &Vec<u32>, i: u32) -> u32 {
    v[(i + 1) as usize]
}

pub fn before(v: &Vec<u32>, i: u32) -> u32 {
    v[(i - 2) as usize]
}

pub fn far(v: &Vec<u32>, i: u32) -> u32 {
    v[(i + 4294967294) as usize]
}

pub fn flag(v: &Vec<bool>, i: u32) -> bool {
    v[(i + 2) as usize]
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in 0..6 {
        let v: Vec<_> = (0..n).map(|i| u32::MAX - i).collect();
        let b: Vec<_> = (0..n).map(|i| i % 2 == 1).collect();
        for i in [0, 1, 2, 3, 5, 0x8000_0000, u32::MAX - 1, u32::MAX] {
            let show = |x: std::thread::Result<u32>| {
                x.map_or_else(|_| "null".to_string(), |n| n.to_string())
            };
            let a = std::panic::catch_unwind(|| after(&v, i));
            let c = std::panic::catch_unwind(|| before(&v, i));
            let d = std::panic::catch_unwind(|| far(&v, i));
            let e = std::panic::catch_unwind(|| flag(&b, i))
                .map_or_else(|_| "null".to_string(), |bit| bit.to_string());
            println!("[{v:?},{b:?},{i},{},{},{},{e}]", show(a), show(c), show(d));
        }
    }
}
