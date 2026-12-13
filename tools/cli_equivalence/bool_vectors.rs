pub fn bit(v: Vec<bool>) -> bool {
    v[0]
}

pub fn put(v: &mut Vec<bool>, n: bool) {
    v.push(n)
}

pub fn choose(v: &Vec<bool>, i: u32) -> bool {
    v[i as usize]
}

pub fn pack(mut v: Vec<bool>, n: bool) -> Vec<bool> {
    v.push(n);
    v
}

pub fn shift(v: &mut Vec<bool>) -> bool {
    v.remove(0)
}

pub fn moved(v: Vec<bool>) -> Vec<bool> {
    v
}

// Exercise both element guards in the same generated module.
pub fn word(v: Vec<u32>) -> u32 {
    v[0]
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for len in 0..5 {
        for mask in 0..(1 << len) {
            let v = (0..len).map(|i| mask & (1 << i) != 0).collect::<Vec<_>>();
            for x in [false, true] {
                let mut out = v.clone();
                put(&mut out, x);
                assert_eq!(out, pack(v.clone(), x));
                assert_eq!(v, moved(v.clone()));
                let first = std::panic::catch_unwind(|| bit(v.clone()));
                let mut rest = v.clone();
                let shifted =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| shift(&mut rest)));
                assert_eq!(first.as_ref().ok(), shifted.as_ref().ok());
                let show = |r: std::thread::Result<bool>| {
                    r.map_or_else(|_| "null".to_owned(), |b| b.to_string())
                };
                let reads =
                    [0, 1, 3, u32::MAX].map(|i| show(std::panic::catch_unwind(|| choose(&v, i))));
                println!(
                    "[{v:?},{x},{out:?},{},{rest:?},[{}]]",
                    show(first),
                    reads.join(",")
                );
            }
        }
    }
}
