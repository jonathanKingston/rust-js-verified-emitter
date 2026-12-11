pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

pub struct Model {
    pub tasks: Vec<Task>,
    pub next_id: u32,
}

pub struct SavedTask {
    pub id: u32,
    pub completed: bool,
    pub title: String,
}

pub struct Snapshot {
    pub version: u32,
    pub next_id: u32,
    pub tasks: Vec<SavedTask>,
}

fn snapshot_version() -> u32 {
    1
}

pub fn snapshot(model: &Model) -> Snapshot {
    let mut tasks = Vec::new();
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        let task = &model.tasks[i as usize];
        tasks.push(SavedTask {
            id: task.id,
            completed: task.done,
            title: String::from(task.title.as_str()),
        });
        i += 1;
    }
    Snapshot {
        version: snapshot_version(),
        next_id: model.next_id,
        tasks,
    }
}

#[cfg(native_oracle)]
fn main() {
    let mut empty = Model {
        tasks: vec![],
        next_id: 1,
    };
    let s = snapshot(&empty);
    assert_eq!((s.version, s.next_id, s.tasks.len()), (1, 1, 0));
    empty.next_id = 77;
    for (id, done, title) in [(7, true, ""), (2, false, "a\0b"), (4, true, " 🚀\n🦀 ")] {
        empty.tasks.push(Task {
            id,
            done,
            title: title.into(),
        });
    }
    let s = snapshot(&empty);
    assert_eq!((s.version, s.next_id, s.tasks.len()), (1, 77, 3));
    empty.tasks[1].title.push('x');
    empty.tasks.clear();
    let got: Vec<_> = s
        .tasks
        .iter()
        .map(|task| (task.id, task.completed, task.title.as_str()))
        .collect();
    assert_eq!(
        got,
        [(7, true, ""), (2, false, "a\0b"), (4, true, " 🚀\n🦀 ")]
    );
    println!(
        "empty and ordered text copy passed; task bytes {}",
        std::mem::size_of::<Task>()
    );
}

#[cfg(external_snapshot_custom_drop)]
impl Drop for SavedTask {
    fn drop(&mut self) {
        self.title.clear();
    }
}
