mod csv;
use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (size, hex) = line.split_once(' ').unwrap();
        let bytes: Vec<_> = (0..hex.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
            .collect();
        let mut state = 0;
        for chunk in bytes.chunks(size.parse().unwrap()) {
            let mut end = 0;
            while end < chunk.len() as u32 {
                let event = csv::scan(chunk, end, state);
                end = event.end;
                state = event.state;
                print!("{}{}{},", end, state, event.kind);
            }
        }
        println!();
    }
}
