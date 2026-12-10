#[path = "record_value_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<_> = line.split_whitespace().collect();
        let count: u32 = args[1].parse().unwrap();
        let enabled: bool = args[2].parse().unwrap();
        let value = std::panic::catch_unwind(|| match args[0] {
            "snapshot" => fixture::snapshot(count, enabled),
            "rewrite" => fixture::rewrite(count, enabled, args[3].parse().unwrap()),
            _ => panic!("unknown native test operation"),
        });
        match value {
            Ok(s) => println!(
                "{{\"before\":{{\"count\":{},\"enabled\":{}}},\"after\":{{\"count\":{},\"enabled\":{}}},\"alias\":{{\"count\":{},\"enabled\":{}}},\"observed\":{}}}",
                s.before.count,
                s.before.enabled,
                s.after.count,
                s.after.enabled,
                s.alias.count,
                s.alias.enabled,
                s.observed
            ),
            Err(_) => println!("panic"),
        }
    }
}
