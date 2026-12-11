mod signed_float;

use std::io::{self, BufRead};
use std::panic;

// JavaScript numbers print the way JSON.stringify would, except that the
// non-finite values and -0 are named so the comparison stays exact.
fn number(value: f64) -> String {
    if value.is_nan() {
        "\"NaN\"".into()
    } else if value.is_infinite() {
        if value > 0.0 {
            "\"Infinity\""
        } else {
            "\"-Infinity\""
        }
        .into()
    } else if value == 0.0 && value.is_sign_negative() {
        "\"-0\"".into()
    } else {
        format!("{value:?}")
    }
}

fn evaluate(operation: &str, args: &[&str]) -> String {
    use signed_float::*;
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    let float = |index: usize| match args[index] {
        "NaN" => f64::NAN,
        "Infinity" => f64::INFINITY,
        "-Infinity" => f64::NEG_INFINITY,
        text => text.parse::<f64>().unwrap(),
    };
    match operation {
        "add_i32" => add_i32(int(0), int(1)).to_string(),
        "sub_i32" => sub_i32(int(0), int(1)).to_string(),
        "mul_i32" => mul_i32(int(0), int(1)).to_string(),
        "div_i32" => div_i32(int(0), int(1)).to_string(),
        "rem_i32" => rem_i32(int(0), int(1)).to_string(),
        "neg_i32" => neg_i32(int(0)).to_string(),
        "less_i32" => less_i32(int(0), int(1)).to_string(),
        "at_most_i32" => at_most_i32(int(0), int(1)).to_string(),
        "equal_i32" => equal_i32(int(0), int(1)).to_string(),
        "offset" => offset(int(0)).to_string(),
        "sign" => sign(int(0)).to_string(),
        "add_f64" => number(add_f64(float(0), float(1))),
        "sub_f64" => number(sub_f64(float(0), float(1))),
        "mul_f64" => number(mul_f64(float(0), float(1))),
        "div_f64" => number(div_f64(float(0), float(1))),
        "rem_f64" => number(rem_f64(float(0), float(1))),
        "neg_f64" => number(neg_f64(float(0))),
        "less_f64" => less_f64(float(0), float(1)).to_string(),
        "at_least_f64" => at_least_f64(float(0), float(1)).to_string(),
        "equal_f64" => equal_f64(float(0), float(1)).to_string(),
        "different_f64" => different_f64(float(0), float(1)).to_string(),
        "scale" => number(scale(float(0))),
        "i32_to_f64" => number(i32_to_f64(int(0))),
        "u32_to_f64" => number(u32_to_f64(unsigned(0))),
        "f64_to_i32" => f64_to_i32(float(0)).to_string(),
        "f64_to_u32" => f64_to_u32(float(0)).to_string(),
        "i32_to_u32" => i32_to_u32(int(0)).to_string(),
        "u32_to_i32" => u32_to_i32(unsigned(0)).to_string(),
        "midpoint" => number(midpoint(float(0), float(1), int(2))),
        "make_point" => {
            let point = make_point(float(0), int(1));
            format!("[{},{},{}]", number(point.x), number(point.y), point.row)
        }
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
