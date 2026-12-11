struct Model {
    count: u32,
    started: bool,
}

struct App {
    model: Model,
    sibling: bool,
}

fn route(model: &mut Model, delta: u32) -> u32 {
    model.started = true;
    model.count = model.count + delta;
    model.count
}

fn via_parent(app: &mut App, delta: u32) -> u32 {
    route(&mut app.model, delta);
    app.model.started = app.sibling;
    app.model.count
}

pub fn run(count: u32, delta: u32) -> u32 {
    let mut app = App {
        model: Model {
            count,
            started: false,
        },
        sibling: false,
    };
    via_parent(&mut app, delta)
}

pub fn run_owned(count: u32, delta: u32) -> u32 {
    let mut app = App {
        model: Model {
            count,
            started: false,
        },
        sibling: false,
    };
    route(&mut app.model, delta)
}
