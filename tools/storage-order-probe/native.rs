// Bounded results: RESULTS.md. Enable overflow checks/unwind; distinct Rust borrows.
#[path = "order.rs"]
mod fixture;

use fixture::Pair;
use std::io::{self, BufRead};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.expect("request read");
        let fields: Vec<_> = line.split_whitespace().collect();
        assert_eq!(fields.len(), 3);
        let action: fn(&mut Pair, &mut Pair) -> u32 = match fields[0] {
            "write_before" => fixture::write_before,
            "write_after" => fixture::write_after,
            _ => panic!("unknown operation"),
        };
        let mut first = Pair { left: fields[1].parse().unwrap(), right: 19 };
        let mut second = Pair { left: fields[2].parse().unwrap(), right: 29 };
        let result = catch_unwind(AssertUnwindSafe(|| action(&mut first, &mut second)));
        let outcome = match result {
            Ok(n) => format!("\"outcome\":\"ok\",\"result\":{n}"),
            Err(_) => "\"outcome\":\"panic\",\"result\":null".into(),
        };
        println!(
            "{{{},\"first\":{{\"left\":{},\"right\":{}}},\"second\":{{\"left\":{},\"right\":{}}}}}",
            outcome, first.left, first.right, second.left, second.right
        );
    }
}
