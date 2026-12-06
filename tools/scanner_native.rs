#[path = "../src/scanner.rs"]
mod scanner;

use std::io::{self, BufRead};
use std::panic;

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let phase = fields.next().unwrap().parse().unwrap();
        let headings = fields.next().unwrap().parse().unwrap();
        let mut state = scanner::ScanState { phase, headings };
        let outcome = panic::catch_unwind(move || {
            for field in fields {
                let mut bytes = Vec::new();
                if field != "-" {
                    for offset in (0..field.len()).step_by(2) {
                        bytes.push(u8::from_str_radix(&field[offset..offset + 2], 16).unwrap());
                    }
                }
                state = scanner::scan(&bytes, state.phase, state.headings);
            }
            state
        });
        match outcome {
            Ok(state) => println!("{} {}", state.phase, state.headings),
            Err(_) => println!("panic"),
        }
    }
}
