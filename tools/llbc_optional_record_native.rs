#[path = "llbc_optional_record_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
        let (flag, word) = input.split_once(' ').unwrap();
        println!("{}", fixture::read(flag.parse().unwrap(), word.parse().unwrap()));
    }
}
