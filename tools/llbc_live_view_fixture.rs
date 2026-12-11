pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Filter {
    All = 17,
    Active = 7,
    Completed = 9000,
}

pub struct Model {
    pub tasks: Vec<Task>,
    pub next_id: u32,
    pub filter: Filter,
}

pub struct View {
    pub rows: Vec<Task>,
    pub active: u32,
    pub total: u32,
    pub filter: Filter,
}

fn task_copy(task: &Task) -> Task {
    Task {
        id: task.id,
        done: task.done,
        title: String::from(task.title.as_str()),
    }
}

pub fn view(model: &Model) -> View {
    let mut rows = Vec::new();
    let mut i = 0u32;
    let mut active = 0u32;
    while (i as usize) < model.tasks.len() {
        let task = &model.tasks[i as usize];
        if !task.done {
            active += 1;
        }
        let show = match model.filter {
            Filter::All => true,
            Filter::Active => !task.done,
            Filter::Completed => task.done,
        };
        if show {
            rows.push(task_copy(task));
        }
        i += 1;
    }
    View {
        rows,
        active,
        total: i,
        filter: model.filter,
    }
}

#[cfg(native_oracle)]
fn main() {
    for (filter, expected) in [
        (Filter::All, vec![7, 8]),
        (Filter::Active, vec![8]),
        (Filter::Completed, vec![7]),
    ] {
        let result = view(&Model {
            tasks: vec![
                Task {
                    id: 7,
                    done: true,
                    title: "first".into(),
                },
                Task {
                    id: 8,
                    done: false,
                    title: "second".into(),
                },
            ],
            next_id: 9,
            filter,
        });
        assert_eq!(
            result.rows.iter().map(|task| task.id).collect::<Vec<_>>(),
            expected
        );
        assert_eq!(
            (result.active, result.total, result.filter as u32),
            (1, 2, filter as u32)
        );
        assert!(
            result
                .rows
                .iter()
                .all(|row| row.title == if row.id == 7 { "first" } else { "second" })
        );
    }
    let result = view(&Model {
        tasks: vec![],
        next_id: 9,
        filter: Filter::Completed,
    });
    assert!(result.rows.is_empty());
    assert_eq!(
        (result.active, result.total, result.filter as u32),
        (0, 0, 9000)
    );
    println!("genuine conditional native fixture passed all four cases");
}

#[cfg(live_view_custom_drop)]
impl Drop for Task {
    fn drop(&mut self) {
        let _ = std::hint::black_box(self.id);
    }
}
