mod generics;

use std::io::{self, BufRead};
use std::panic;

fn evaluate(operation: &str, args: &[&str]) -> String {
    use generics::*;
    let unsigned = |index: usize| args[index].parse::<u32>().unwrap();
    let int = |index: usize| args[index].parse::<i32>().unwrap();
    let boolean = |index: usize| args[index].parse::<bool>().unwrap();
    match operation {
        "pick_u32" => pick_u32(boolean(0), unsigned(1), unsigned(2)).to_string(),
        "pick_bool" => pick_bool(boolean(0), boolean(1), boolean(2)).to_string(),
        "pick_i32" => pick_i32(boolean(0), int(1), int(2)).to_string(),
        "square_total" => square_total(unsigned(0)).to_string(),
        "rect_total" => rect_total(unsigned(0), unsigned(1)).to_string(),
        "mixed" => mixed(unsigned(0), unsigned(1), unsigned(2)).to_string(),
        "scores" => scores(unsigned(0), unsigned(1)).to_string(),
        "sides_total" => sides_total().to_string(),
        "repeated" => repeated(unsigned(0), unsigned(1)).to_string(),
        "chosen_total" => chosen_total(boolean(0), unsigned(1), unsigned(2)).to_string(),
        "swapped_left" => swapped_left(unsigned(0), unsigned(1)).to_string(),
        "swapped_flag" => swapped_flag(boolean(0), boolean(1)).to_string(),
        "make_pair" => {
            let pair = make_pair(int(0), int(1));
            format!("{},{}", pair.left, pair.right)
        }
        "tiles" => tiles(unsigned(0), boolean(1)).to_string(),
        _ => panic!("unknown operation {operation}"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split(' ');
        let operation = parts.next().unwrap().to_owned();
        let args: Vec<_> = parts.map(str::to_owned).collect();
        let result = panic::catch_unwind(|| {
            evaluate(&operation, &args.iter().map(String::as_str).collect::<Vec<_>>())
        });
        println!("{}", result.unwrap_or_else(|_| "panic".into()));
    }
}
