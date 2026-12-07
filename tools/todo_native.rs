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
        let changed = match action {
            4 => {
                model = todo::restore(&todo::snapshot(&model));
                false
            }
            5 => todo::edit(&mut model, id, title),
            6 => todo::set_all(&mut model, id == 1),
            7 => todo::clear_completed(&mut model),
            _ => todo::dispatch(&mut model, action, id, title),
        };
        let view = todo::view(&model);
        println!(
            "{changed} {} {} {}",
            view.active, view.total, view.filter as u32
        );
        for row in view.rows {
            print!("{} {} ", row.id, row.done);
            for byte in row.title.bytes() {
                print!("{byte:02x}");
            }
            println!();
        }
    }
    check_restore();
}

fn check_restore() {
    let mut model = todo::new_model();
    assert!(todo::dispatch(&mut model, 0, 0, "A"));
    assert!(todo::dispatch(&mut model, 0, 0, "B"));
    let mut saved = todo::snapshot(&model);
    saved.tasks[0].title = String::from("  café 🦀  ");
    assert_eq!(todo::view(&todo::restore(&saved)).rows[0].title, "café 🦀");

    saved.tasks[1].id = saved.tasks[0].id;
    assert_eq!(todo::view(&todo::restore(&saved)).total, 0);

    let mut saved = todo::snapshot(&model);
    saved.version += 1;
    assert_eq!(todo::view(&todo::restore(&saved)).total, 0);
}
