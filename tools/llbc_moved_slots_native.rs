#[path = "llbc_moved_slots_fixture.rs"]
mod fixture;

use std::io::{self, BufRead};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let (switch, count) = line.split_once(' ').unwrap();
        let flag = switch == "1";
        let count = count.parse().unwrap();
        match std::panic::catch_unwind(|| fixture::select(flag, count)) {
            Ok(saved) => {
                assert!(saved.items.is_empty());
                println!("{{\"count\":{},\"items\":[]}}", saved.count);
            }
            Err(_) => println!("panic"),
        }
    }
}
