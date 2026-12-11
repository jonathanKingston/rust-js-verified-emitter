//! Handwritten native adapter for the isolated empty-vector fixture only.
#[allow(dead_code)]
#[path = "fixtures/aeneas-vector-empty.rs"]
mod fixture;
use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        match line.unwrap().as_str() {
            "empty_tasks" => {
                assert!(fixture::empty_tasks().is_empty());
                println!("[]");
            }
            "empty_bytes" => {
                assert!(fixture::empty_bytes().is_empty());
                println!("[]");
            }
            "empty_numbers" => {
                assert!(fixture::empty_numbers().is_empty());
                println!("[]");
            }
            "empty_flags" => {
                assert!(fixture::empty_flags().is_empty());
                println!("[]");
            }
            "empty_text" => {
                assert!(fixture::empty_text().is_empty());
                println!("[]");
            }
            "container" => {
                let value = fixture::container();
                assert!(value.tasks.is_empty());
                println!("{{\"tasks\":[],\"next_id\":{}}}", value.next_id);
            }
            _ => panic!("unknown fixture observation"),
        }
    }
}
