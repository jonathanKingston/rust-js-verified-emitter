#[allow(dead_code)] // The rest of the fixture consists of source-refusal roots.
#[path = "llbc_optional_u32_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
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
