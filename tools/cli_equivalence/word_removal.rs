pub fn transfer(v: Vec<u32>) -> Vec<u32> {
    v
}

pub fn take(mut v: Vec<u32>) -> u32 {
    v.remove(0)
}

pub fn shift(v: &mut Vec<u32>) -> u32 {
    v.remove(0)
}

pub fn second(v: &mut Vec<u32>) -> u32 {
    v.remove(1)
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for n in 0..6 {
        for x in [0_u32, 9, 0x8000_0000, u32::MAX] {
            let v = (0..n).map(|i| x.wrapping_add(i)).collect::<Vec<_>>();
            let show = |r: std::thread::Result<u32>| {
                r.map_or_else(|_| "null".to_string(), |i| i.to_string())
            };
            let owned = show(std::panic::catch_unwind(|| take(v.clone())));
            let drain = |f: fn(&mut Vec<u32>) -> u32| {
                let mut a = v.clone();
                let value = show(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || f(&mut a),
                )));
                (value, a)
            };
            let (first, after) = drain(shift);
            let (next, rest) = drain(second);
            assert_eq!(first, owned);
            assert_eq!(transfer(v.clone()), v);
            println!("[{v:?},{first},{after:?},{next},{rest:?}]");
        }
    }
}
