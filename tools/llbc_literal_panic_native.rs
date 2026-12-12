#[allow(dead_code)] // The dynamic formatting root is a source refusal control.
#[path = "llbc_literal_panic_fixture.rs"]
mod fixture;

use std::io::{self, BufRead};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        let [call, flag, value] = fields.as_slice() else {
            panic!("invalid fixture input")
        };
        let flag = flag.parse().unwrap();
        let value = value.parse().unwrap();
        let result = std::panic::catch_unwind(|| match *call {
            "check" => fixture::check(flag, value),
            "ordered" => fixture::ordered(flag, value),
            "delayed" => fixture::delayed(flag, value),
            _ => unreachable!("invalid fixture root"),
        });
        match result {
            Ok(value) => println!("{value}"),
            Err(error) => {
                let message = error.downcast_ref::<&str>().unwrap();
                match *message {
                    "literal fixture π" | "check after addition" | "second trip" => {
                        println!("explicit")
                    }
                    "attempt to add with overflow" => println!("overflow"),
                    _ => std::panic::resume_unwind(error),
                }
            }
        }
    }
}
