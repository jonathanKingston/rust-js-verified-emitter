#[path = "llbc_optional_scalar_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn option<T: std::fmt::Display>(value: Option<T>) -> String {
    match value {
        Some(value) => format!("{{\"value\":{value}}}"),
        None => "null".into(),
    }
}

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
        let fields: Vec<_> = input.split(' ').collect();
        let output = match fields[0] {
            "0" => fixture::read(fields[1].parse().unwrap(), fields[2].parse().unwrap()).to_string(),
            "1" => option(fixture::wrap(fields[1].parse().unwrap(), fields[2].parse().unwrap())),
            "2" => option(fixture::either(fields[1].parse().unwrap(), fields[2].parse().unwrap())),
            _ => unreachable!(),
        };
        println!("{output}");
    }
}
