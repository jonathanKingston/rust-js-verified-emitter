mod bit_ops;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use bit_ops::*;
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "mul_u32" => mul_u32(unsigned(0), unsigned(1)).to_string(),
        "div_u32" => div_u32(unsigned(0), unsigned(1)).to_string(),
        "rem_u32" => rem_u32(unsigned(0), unsigned(1)).to_string(),
        "and_u32" => and_u32(unsigned(0), unsigned(1)).to_string(),
        "or_u32" => or_u32(unsigned(0), unsigned(1)).to_string(),
        "xor_u32" => xor_u32(unsigned(0), unsigned(1)).to_string(),
        "not_u32" => not_u32(unsigned(0)).to_string(),
        "shl_u32" => shl_u32(unsigned(0), unsigned(1)).to_string(),
        "shr_u32" => shr_u32(unsigned(0), unsigned(1)).to_string(),
        "and_i32" => and_i32(int(0), int(1)).to_string(),
        "or_i32" => or_i32(int(0), int(1)).to_string(),
        "xor_i32" => xor_i32(int(0), int(1)).to_string(),
        "not_i32" => not_i32(int(0)).to_string(),
        "shl_i32" => shl_i32(int(0), unsigned(1)).to_string(),
        "shr_i32" => shr_i32(int(0), unsigned(1)).to_string(),
        "shr_by_i32" => shr_by_i32(unsigned(0), int(1)).to_string(),
        "low_byte" => low_byte(unsigned(0)).to_string(),
        "pack" => pack(unsigned(0), unsigned(1)).to_string(),
        "even" => even(unsigned(0)).to_string(),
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
