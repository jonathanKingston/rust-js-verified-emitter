include!("llbc_disjoint_loans_fixture.rs");
use std::io::{self, BufRead};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace().map(|v| v.parse::<u32>().unwrap());
        let value = fields.next().unwrap();
        let delta = fields.next().unwrap();
        assert!(fields.next().is_none());
        let mut target = Cell {
            value,
            begun: false,
        };
        let event = Cell {
            value: delta,
            begun: false,
        };
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            consume(&mut target, &event)
        }));
        match result {
            Ok(answer) => {
                assert_eq!(run(value, delta), answer);
                println!(
                    "{{\"outcome\":\"ok\",\"answer\":{},\"value\":{},\"begun\":{},\"event\":{},\"eventBegun\":{}}}",
                    answer, target.value, target.begun, event.value, event.begun
                );
            }
            Err(_) => {
                println!(
                    "{{\"outcome\":\"panic\",\"value\":{},\"begun\":{},\"event\":{},\"eventBegun\":{}}}",
                    target.value, target.begun, event.value, event.begun
                );
            }
        }
    }
}
