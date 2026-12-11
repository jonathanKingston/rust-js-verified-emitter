// Exercise the unchanged restore implementation behind a distinct checked host table.
#[path = "../src/todo.rs"]
pub mod todo;

unsafe extern "Rust" {
    safe fn open_snapshot(case: u32) -> Option<todo::Snapshot>;
}

pub fn replay(case: u32) -> todo::Model {
    match open_snapshot(case) {
        Some(saved) => todo::restore(&saved),
        None => todo::new_model(),
    }
}

#[cfg(native_oracle)]
#[unsafe(export_name = "open_snapshot")]
pub fn native_open(case: u32) -> Option<todo::Snapshot> {
    use todo::{SavedTask, Snapshot};
    let task = |id, completed, title: &str| SavedTask {
        id,
        completed,
        title: title.into(),
    };
    let (version, next_id, tasks) = match case {
        0 => return None,
        1 => (1, 7, vec![]),
        2 => (
            1,
            9,
            vec![
                task(1, true, " \u{85}λ\0🚀\u{3000} "),
                task(6, false, "task"),
            ],
        ),
        3 => (2, 9, vec![task(1, false, "unused")]),
        4 => (1, 0, vec![task(1, false, "unused")]),
        5 => (
            1,
            9,
            vec![task(1, false, "first"), task(1, true, "duplicate")],
        ),
        6 => (1, 9, vec![task(9, false, "too far")]),
        7 => (1, 9, vec![task(1, false, "\u{a0}\t\n")]),
        _ => (1, u32::MAX, vec![task(u32::MAX - 1, true, "last")]),
    };
    Some(Snapshot {
        version,
        next_id,
        tasks,
    })
}

#[cfg(native_oracle)]
fn main() {
    for case in 0..9 {
        let result = replay(case);
        print!("{},{}", result.next_id, result.filter as u32);
        for task in result.tasks {
            print!(";{},{},", task.id, u32::from(task.done));
            for byte in task.title.bytes() {
                print!("{byte:02x}");
            }
        }
        println!();
    }
}
