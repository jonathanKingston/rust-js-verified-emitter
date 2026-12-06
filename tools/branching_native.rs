mod branching;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use branching::*;
    let number = |index: usize| args[index].parse::<u32>().unwrap();
    let boolean = |index: usize| args[index].parse::<bool>().unwrap();
    match operation {
        "equal_u32" => equal_u32(number(0), number(1)).to_string(),
        "different_u32" => different_u32(number(0), number(1)).to_string(),
        "equal_bool" => equal_bool(boolean(0), boolean(1)).to_string(),
        "different_bool" => different_bool(boolean(0), boolean(1)).to_string(),
        "both" => both(boolean(0), boolean(1), boolean(2)).to_string(),
        "either" => either(boolean(0), boolean(1), boolean(2)).to_string(),
        "classify" => classify(number(0), boolean(1)).to_string(),
        _ => unreachable!("unknown fixture operation"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_whitespace().collect();
        let (operation, args) = fields.split_first().unwrap();
        let outcome = panic::catch_unwind(|| evaluate(operation, args));
        println!("{}", outcome.unwrap_or_else(|_| "panic".to_owned()));
    }
}
