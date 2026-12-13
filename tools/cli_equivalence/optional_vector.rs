pub fn first(input: Option<Vec<u32>>) -> u32 {
    match input {
        Some(values) => values[0],
        None => 0,
    }
}

pub fn next(input: Option<Vec<u32>>) -> u32 {
    match input {
        Some(values) => values[1],
        None => 4294967295,
    }
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 2, 17, 1 << 31, u32::MAX] {
        for m in [0, u32::MAX] {
            let values = || Some(vec![n, m]);
            println!(
                "[{n},{m},{},{},{},{}]",
                first(values()),
                next(values()),
                first(None),
                next(None)
            );
        }
    }
}
