//! Native Rust observations of local mutation and the write-before-failure case.
use std::io::BufRead;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[allow(dead_code)]
#[path = "fixtures/aeneas-private-product.rs"]
mod fixture;

fn main() {
    if std::env::args().nth(1).as_deref() == Some("--write-before-failure") {
        std::panic::set_hook(Box::new(|_| {}));
        let mut state = fixture::ScalarState { value: 17 };
        let result = catch_unwind(AssertUnwindSafe(|| {
            fixture::overwrite_and_add(&mut state, u32::MAX, 1)
        }));
        assert!(result.is_err());
        println!("{{\"failed\":true,\"value\":{}}}", state.value);
        return;
    }

    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<_> = line.split_whitespace().collect();
        let ["0", value, replacement, accept] = words.as_slice() else {
            panic!("expected value replacement accept");
        };
        let row = fixture::observe_adjust(
            value.parse().unwrap(),
            replacement.parse().unwrap(),
            accept.parse().unwrap(),
        );
        println!("{{\"changed\":{},\"value\":{}}}", row.changed, row.value);
    }
}
