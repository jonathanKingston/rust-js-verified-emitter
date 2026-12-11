pub struct Task {
    pub id: u32,
}

pub struct Model {
    pub tasks: Vec<Task>,
}

pub fn new_model() -> Model {
    Model { tasks: Vec::new() }
}
