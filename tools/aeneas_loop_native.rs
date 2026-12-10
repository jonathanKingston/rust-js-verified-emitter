#[path = "aeneas_loop_fixture.rs"]
mod source;
use std::io::{self, BufRead};
fn state_json(value: source::LoopState) -> String {
    format!(
        "{{\"value\":{},\"enabled\":{}}}",
        value.value, value.enabled
    )
}
fn snapshot_json(value: source::LoopSnapshot) -> String {
    format!(
        "{{\"before\":{},\"after\":{}}}",
        state_json(value.before),
        state_json(value.after)
    )
}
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
        let result = std::panic::catch_unwind(|| match id {
            0 => source::rotate(n, a, b).to_string(),
            1 => {
                source::captured(n, a);
                "unit".into()
            }
            2 => source::flip(n, a != 0).to_string(),
            3 => source::classify(n, a).to_string(),
            4 => source::calls(n, a).to_string(),
            5 => {
                source::guarded(n, a);
                "unit".into()
            }
            6 => {
                source::nested(n, a, b);
                "unit".into()
            }
            7 => state_json(source::record(n, a)),
            8 => snapshot_json(source::snapshot(n, a)),
            9 => snapshot_json(source::multi(n, a, b)),
            10 => snapshot_json(source::complex(n, a, b)),
            _ => panic!("unknown function"),
        });
        println!("{}", result.unwrap_or_else(|_| "panic".into()));
    }
}
