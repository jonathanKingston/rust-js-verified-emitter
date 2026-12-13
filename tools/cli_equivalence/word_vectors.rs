// A by-value indexed receiver, an owned move after push and a mutable
// reborrow. Cargo and Charon do not include the native oracle in the LLBC.
pub fn first(v: Vec<u32>) -> u32 {
    v[0]
}

pub fn third(v: Vec<u32>) -> u32 {
    v[2]
}

pub fn append(mut v: Vec<u32>, x: u32) -> Vec<u32> {
    v.push(x);
    v
}

pub fn extend(v: &mut Vec<u32>, x: u32) {
    v.push(x)
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for count in 0..6 {
        for x in [0, 1, 17, 0x8000_0000, u32::MAX] {
            let mut v = (0..count).map(|i| x.wrapping_add(i)).collect::<Vec<_>>();
            let inspect = |read: fn(Vec<u32>) -> u32| {
                std::panic::catch_unwind(|| read(v.clone()))
                    .map_or_else(|_| "null".to_string(), |n| n.to_string())
            };
            let a = inspect(first);
            let b = inspect(third);
            let out = append(v.clone(), x);
            print!("[{v:?},{x},{a},{b},");
            extend(&mut v, x);
            assert_eq!(v, out);
            println!("{out:?}]");
        }
    }
}
