mod compare_not;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use compare_not::*;
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "le_u32" => le_u32(unsigned(0), unsigned(1)).to_string(),
        "ge_u32" => ge_u32(unsigned(0), unsigned(1)).to_string(),
        "le_u8" => le_u8(unsigned(0), unsigned(1)).to_string(),
        "lt_u8" => lt_u8(unsigned(0), unsigned(1)).to_string(),
        "ge_usize" => ge_usize(unsigned(0), unsigned(1)).to_string(),
        "gt_usize" => gt_usize(unsigned(0), unsigned(1)).to_string(),
        "not" => not(args[0].parse().unwrap()).to_string(),
        "outside" => outside(unsigned(0), unsigned(1), unsigned(2)).to_string(),
        "clamp" => clamp(unsigned(0), unsigned(1), unsigned(2)).to_string(),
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
