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

pub fn new_model() -> Model {
    Model {
        tasks: Vec::new(),
        next_id: 1,
        filter: 0,
    }
}

fn add(model: &mut Model, input: &str) -> bool {
    let title = input.trim();
    if title.is_empty() || model.next_id == 4_294_967_295 {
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

pub fn edit(model: &mut Model, id: u32, input: &str) -> bool {
    let title = input.trim();
    if title.is_empty() {
        return change(model, id, true);
    }
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        let task = &mut model.tasks[i as usize];
        if task.id == id {
            task.title = String::from(title);
            return true;
        }
        i += 1;
    }
    false
}

pub fn set_all(model: &mut Model, completed: bool) -> bool {
    let mut changed = false;
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        let task = &mut model.tasks[i as usize];
        if task.done != completed {
            task.done = completed;
            changed = true;
        }
        i += 1;
    }
    changed
}

pub fn clear_completed(model: &mut Model) -> bool {
    let mut changed = false;
    let mut i = 0u32;
    while (i as usize) < model.tasks.len() {
        if model.tasks[i as usize].done {
            model.tasks.remove(i as usize);
            changed = true;
        } else {
            i += 1;
        }
    }
    changed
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

pub fn restore(saved: &Snapshot) -> Model {
    if saved.version != snapshot_version() || saved.next_id == 0 {
        return new_model();
    }
    let mut model = new_model();
    let mut i = 0u32;
    let mut previous_id = 0u32;
    while (i as usize) < saved.tasks.len() {
        let task = &saved.tasks[i as usize];
        let title = task.title.as_str().trim();
        if !(previous_id < task.id) || !(task.id < saved.next_id) || title.is_empty() {
            return new_model();
        }
        model.tasks.push(Task {
            id: task.id,
            done: task.completed,
            title: String::from(title),
        });
        previous_id = task.id;
        i += 1;
    }
    model.next_id = saved.next_id;
    model
}
