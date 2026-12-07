#[path = "../src/todo.rs"]
mod todo;

use std::io::{self, BufRead};

fn main() {
    let mut model = todo::new_model();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.splitn(3, '\t');
        let action = parts.next().unwrap().parse().unwrap();
        let id = parts.next().unwrap().parse().unwrap();
        let title = parts.next().unwrap();
        let changed = todo::dispatch(&mut model, action, id, title);
        let view = todo::view(&model);
        println!("{changed} {} {} {}", view.active, view.total, view.filter);
        for row in view.rows {
            print!("{} {} ", row.id, row.done);
            for byte in row.title.bytes() {
                print!("{byte:02x}");
            }
            println!();
        }
    }
}
