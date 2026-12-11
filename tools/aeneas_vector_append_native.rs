//! Native observations for the pinned append source fixture.
use std::io::BufRead;

#[allow(dead_code)]
#[path = "fixtures/aeneas-vector-append.rs"]
mod fixture;

fn main() {
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<_> = line.split_whitespace().collect();
        match words.as_slice() {
            ["0", first, second] => {
                let values = fixture::append_two(first.parse().unwrap(), second.parse().unwrap());
                println!("{values:?}");
            }
            ["1", flag] => {
                let values = fixture::append_flag(flag.parse().unwrap());
                println!("{values:?}");
            }
            ["2", id, active] => {
                let values = fixture::append_record(id.parse().unwrap(), active.parse().unwrap());
                assert_eq!(values.len(), 1);
                println!(
                    "[{{\"id\":{},\"active\":{}}}]",
                    values[0].id, values[0].active
                );
            }
            _ => panic!("unexpected append native observation input"),
        }
    }
}
