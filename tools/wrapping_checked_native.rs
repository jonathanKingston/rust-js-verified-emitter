mod wrapping_checked;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use wrapping_checked::*;
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    match operation {
        "wrapping_add_u32" => wrapping_add_u32(unsigned(0), unsigned(1)).to_string(),
        "wrapping_sub_u32" => wrapping_sub_u32(unsigned(0), unsigned(1)).to_string(),
        "wrapping_mul_u32" => wrapping_mul_u32(unsigned(0), unsigned(1)).to_string(),
        "wrapping_neg_u32" => wrapping_neg_u32(unsigned(0)).to_string(),
        "wrapping_shl_u32" => wrapping_shl_u32(unsigned(0), unsigned(1)).to_string(),
        "wrapping_shr_u32" => wrapping_shr_u32(unsigned(0), unsigned(1)).to_string(),
        "wrapping_add_i32" => wrapping_add_i32(int(0), int(1)).to_string(),
        "wrapping_sub_i32" => wrapping_sub_i32(int(0), int(1)).to_string(),
        "wrapping_mul_i32" => wrapping_mul_i32(int(0), int(1)).to_string(),
        "wrapping_neg_i32" => wrapping_neg_i32(int(0)).to_string(),
        "wrapping_shl_i32" => wrapping_shl_i32(int(0), unsigned(1)).to_string(),
        "wrapping_shr_i32" => wrapping_shr_i32(int(0), unsigned(1)).to_string(),
        "checked_add_u32" => checked_add_u32(unsigned(0), unsigned(1)).to_string(),
        "checked_sub_u32" => checked_sub_u32(unsigned(0), unsigned(1)).to_string(),
        "checked_mul_u32" => checked_mul_u32(unsigned(0), unsigned(1)).to_string(),
        "checked_div_u32" => checked_div_u32(unsigned(0), unsigned(1)).to_string(),
        "checked_rem_u32" => checked_rem_u32(unsigned(0), unsigned(1)).to_string(),
        "checked_add_i32" => checked_add_i32(int(0), int(1)).to_string(),
        "checked_sub_i32" => checked_sub_i32(int(0), int(1)).to_string(),
        "checked_mul_i32" => checked_mul_i32(int(0), int(1)).to_string(),
        "checked_div_i32" => checked_div_i32(int(0), int(1)).to_string(),
        "checked_rem_i32" => checked_rem_i32(int(0), int(1)).to_string(),
        "checked_neg_i32" => checked_neg_i32(int(0)).to_string(),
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
