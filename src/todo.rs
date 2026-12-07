pub struct Task {
    pub id: u32,
    pub done: bool,
    pub title: String,
}

pub struct Model {
    pub tasks: Vec<Task>,
    pub next_id: u32,
    pub filter: u32,
}

pub struct View {
    pub rows: Vec<Task>,
    pub active: u32,
    pub total: u32,
    pub filter: u32,
}

pub fn new_model() -> Model {
    Model {
        tasks: Vec::new(),
        next_id: 1,
        filter: 0,
    }
}

fn valid_title(title: &str) -> bool {
    !title.is_empty() && title.len() < 601
}

fn add(model: &mut Model, input: &str) -> bool {
    let title = input.trim();
    if !valid_title(title) || !(model.tasks.len() < 100) || model.next_id == 4_294_967_295 {
        return false;
    }
    let id = model.next_id;
    model.tasks.push(Task {
        id,
        done: false,
        title: String::from(title),
    });
    model.next_id += 1;
    true
}

fn change(model: &mut Model, id: u32, remove: bool) -> bool {
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        if model.tasks[i as usize].id == id {
            if remove {
                model.tasks.remove(i as usize);
            } else {
                model.tasks[i as usize].done = !model.tasks[i as usize].done;
            }
            return true;
        }
        i += 1;
    }
    false
}

/// Actions: add, toggle, remove, and set the filter. Returns whether to save.
pub fn dispatch(model: &mut Model, action: u32, id: u32, input: &str) -> bool {
    match action {
        0 => add(model, input),
        1 => change(model, id, false),
        2 => change(model, id, true),
        3 => {
            if id < 3 {
                model.filter = id;
            }
            false
        }
        _ => false,
    }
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
            1 => !task.done,
            2 => task.done,
            _ => true,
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
