// Native control; bounded results in RESULTS.md. Enable overflow checks and unwind.
#[path = "reference_storage.rs"]
mod fixture;

use fixture::{Outer, Pair};
use std::io::{self, BufRead};
use std::panic::{AssertUnwindSafe, catch_unwind};

fn pair_json(pair: &Pair) -> String {
    format!("{{\"left\":{},\"right\":{}}}", pair.left, pair.right)
}

fn result_json(outcome: Result<Option<u32>, Box<dyn std::any::Any + Send>>) -> String {
    match outcome {
        Ok(Some(value)) => format!("\"outcome\":\"ok\",\"result\":{value}"),
        Ok(None) => "\"outcome\":\"ok\",\"result\":null".into(),
        Err(_) => "\"outcome\":\"panic\",\"result\":null".into(),
    }
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.expect("native request read failed");
        let mut fields = line.split_whitespace();
        let operation = fields.next().expect("missing operation");
        let values: Vec<u32> = fields.map(|v| v.parse().expect("invalid u32 input")).collect();
        let response = match operation {
            "local_call" => {
                assert_eq!(values.len(), 1);
                let outcome = catch_unwind(|| Some(fixture::local_call(values[0])));
                format!("{{{}}}", result_json(outcome))
            }
            "write_then_check" | "observe_then_write" => {
                assert_eq!(values.len(), 2);
                let mut pair = Pair { left: values[0], right: values[1] };
                // State lives outside the unwind closure, so earlier writes are
                // inspected even after a panic. No return-time copyback adapter.
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    if operation == "write_then_check" {
                        fixture::write_then_check(&mut pair);
                        None
                    } else {
                        Some(fixture::observe_then_write(&mut pair))
                    }
                }));
                format!("{{{},\"pair\":{}}}", result_json(outcome), pair_json(&pair))
            }
            "nested_call" => {
                assert_eq!(values.len(), 3);
                let mut outer = Outer {
                    pair: Pair { left: values[0], right: values[1] },
                    saved: values[2],
                };
                let outcome = catch_unwind(AssertUnwindSafe(|| Some(fixture::nested_call(&mut outer))));
                format!("{{{},\"outer\":{{\"pair\":{},\"saved\":{}}}}}",
                    result_json(outcome), pair_json(&outer.pair), outer.saved)
            }
            "distinct_arguments" => {
                assert_eq!(values.len(), 4);
                let mut first = Pair { left: values[0], right: values[1] };
                let mut second = Pair { left: values[2], right: values[3] };
                let outcome = catch_unwind(AssertUnwindSafe(|| {
                    Some(fixture::distinct_arguments(&mut first, &mut second))
                }));
                format!("{{{},\"first\":{},\"second\":{}}}",
                    result_json(outcome), pair_json(&first), pair_json(&second))
            }
            _ => panic!("unknown native operation"),
        };
        println!("{response}");
    }
}
