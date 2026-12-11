#[allow(dead_code)] // The rest of the fixture consists of source-refusal roots.
#[path = "llbc_optional_u32_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
        if let Some((operation, args)) = input.split_once(':') {
            let (present, value) = args.split_once(':').unwrap();
            let present = present.parse().unwrap();
            let value = value.parse().unwrap();
            let result = match operation {
                "read" => fixture::read_editing(present, value),
                "twice" => fixture::read_editing_twice(present, value),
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
