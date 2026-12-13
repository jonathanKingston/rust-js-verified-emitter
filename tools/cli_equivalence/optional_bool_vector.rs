pub fn first(input: Option<Vec<bool>>) -> bool {
    match input {
        Some(values) => values[0],
        None => false,
    }
}

pub fn next(input: Option<Vec<bool>>) -> bool {
    match input {
        Some(values) => values[1],
        None => true,
    }
}

#[cfg(native_oracle)]
fn main() {
    for n in [false, true] {
        for m in [false, true] {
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
