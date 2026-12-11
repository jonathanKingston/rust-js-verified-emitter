#![allow(dead_code)]

struct Model {
    count: u32,
}

struct State {
    model: Model,
    editing: Option<u32>,
}

fn render(model: &Model, editing: &Option<u32>) -> u32 {
    let mut matched = 0;
    let mut id = 0;
    while id < model.count {
        let editing_here = match *editing {
            Some(active) => active == id,
            None => false,
        };
        if editing_here {
            matched += 1;
        }
        id += 1;
    }
    matched
}

fn when_readonly(state: &State) -> u32 {
    render(&state.model, &state.editing)
}

pub fn run(editing: Option<u32>, count: u32) -> u32 {
    let state = State {
        model: Model { count },
        editing,
    };
    when_readonly(&state)
}

fn observe_indirectly(editing: &Option<u32>) -> u32 {
    match *editing {
        Some(active) => active,
        None => 0,
    }
}

fn render_with_alias(model: &Model, editing: &Option<u32>) -> u32 {
    let observed = observe_indirectly(editing);
    render(model, editing) + observed
}

fn call_with_alias(state: &State) -> u32 {
    render_with_alias(&state.model, &state.editing)
}

fn render_writable(model: &Model, editing: &mut Option<u32>) -> u32 {
    *editing = Some(model.count);
    render(model, editing)
}

fn call_writable(state: &mut State) -> u32 {
    render_writable(&state.model, &mut state.editing)
}

fn render_escape<'a>(model: &Model, editing: &'a Option<u32>) -> &'a Option<u32> {
    let _ = model.count;
    editing
}

fn call_escape(state: &State) -> &Option<u32> {
    render_escape(&state.model, &state.editing)
}
