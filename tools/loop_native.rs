#[path = "loop_fixture.rs"]
mod source;
use std::io::{self, BufRead};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let numbers: Vec<u32> = line
            .split_whitespace()
            .map(|n| n.parse().unwrap())
            .collect();
        let [id, n, a, b] = numbers[..] else {
            panic!("input");
        };
        let outcome = std::panic::catch_unwind(|| match id {
            0 => source::rotate(n, a, b).to_string(),
            1 => source::calls(n, a).to_string(),
            2 => source::initialized(n).to_string(),
            3 => source::nested(n, a).to_string(),
            4 => source::classify(n, a).to_string(),
            5 => {
                source::ignored(n, a);
                "unit".into()
            }
            6 => {
                let r = source::record(n, a);
                format!("{{\"value\":{},\"enabled\":{}}}", r.value, r.enabled)
            }
            _ => panic!("unknown root"),
        });
        println!("{}", outcome.unwrap_or_else(|_| "panic".into()));
    }
}
