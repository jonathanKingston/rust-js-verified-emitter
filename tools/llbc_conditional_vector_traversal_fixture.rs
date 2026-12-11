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
