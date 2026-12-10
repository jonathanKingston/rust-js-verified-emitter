#[path = "aeneas_byte_matches_fixture.rs"]
mod source;
use std::io::{self, BufRead};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_whitespace();
        let name = parts.next().unwrap();
        let args: Vec<u32> = parts.map(|v| v.parse().unwrap()).collect();
        let result = std::panic::catch_unwind(|| match name {
            "boundary" => source::boundary(args[0] as u8),
            "grouped" => source::grouped(args[0] as u8).into(),
            "local" => source::local(args[0]),
            "returning" => source::returning(args[0] as u8).into(),
            "looping" => source::looping(args[0] as u8, args[1]),
            _ => panic!("unknown request"),
        });
        match result {
            Ok(value) => println!("{value}"),
            Err(_) => println!("\"panic\""),
        }
    }
}
