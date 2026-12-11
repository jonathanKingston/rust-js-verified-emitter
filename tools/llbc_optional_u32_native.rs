#[allow(dead_code)] // The rest of the fixture consists of source-refusal roots.
#[path = "llbc_optional_u32_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
        if let Some((operation, args)) = input.split_once(':') {
            let mut fields = args.split(':');
            let present = fields.next().unwrap().parse().unwrap();
            let value = fields.next().unwrap().parse().unwrap();
            let steps = fields.next().map(|steps| steps.parse().unwrap());
            assert!(fields.next().is_none());
            let result = match operation {
                "read" => fixture::read_editing(present, value),
                "twice" => fixture::read_editing_twice(present, value),
                "loop" => fixture::loop_editing(present, value, steps.unwrap()),
                "nested" => fixture::loop_nested(present, value, steps.unwrap()),
                _ => unreachable!("unknown test operation"),
            };
            println!("{result}");
            continue;
        }
        let editing = match input.as_str() {
            "none" => fixture::owned_editing(),
            "zero" => fixture::owned_zero(),
            "max" => fixture::owned_max(),
            value => fixture::owned_some(value.parse().unwrap()),
        }
        .editing;
        match editing {
            None => println!(r#"{{"editing":null}}"#),
            Some(value) => println!(r#"{{"editing":{{"value":{value}}}}}"#),
        }
    }
}
