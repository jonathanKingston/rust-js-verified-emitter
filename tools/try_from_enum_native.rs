//! Line-oriented companion to the original conversion fixture.
mod try_from_enum;
use std::{
    io::{self, BufRead},
    panic,
};

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (name, code) = line.split_once(' ').unwrap();
        let code = code.parse::<u32>().unwrap();
        let method = match name {
            "classify" => try_from_enum::classify,
            "remapped" => try_from_enum::remapped,
            _ => panic!("invalid conversion request"),
        };
        match panic::catch_unwind(|| method(code)) {
            Ok(n) => println!("{n}"),
            Err(_) => println!("panic"),
        }
    }
}
