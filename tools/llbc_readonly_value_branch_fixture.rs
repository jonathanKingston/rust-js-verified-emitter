pub struct Saved {
    pub value: u32,
}

unsafe extern "Rust" {
    safe fn open_saved(key: &str) -> Option<Saved>;
    safe fn text_word(text: &str) -> u32;
}

struct Counter {
    value: u32,
}

struct State {
    inputs: Inputs,
    editing: Option<u32>,
}

struct Inputs {
    model: Counter,
    receiver: Counter,
    show: bool,
}

struct Page {
    active: u32,
    total: u32,
}

fn view(model: &Counter) -> Page {
    Page {
        active: model.value,
        total: model.value,
    }
}

fn read(receiver: &Counter, active: bool) -> u32 {
    if active { receiver.value } else { 0 }
}

fn select_length(text: &str) -> u32 {
    text_word(text)
}

fn render(state: &Inputs, editing: &Option<u32>) -> u32 {
    let page = view(&state.model);
    let count_when_equal = read(&state.receiver, page.active == page.total);
    let show = state.show;
    let mut value = read(&state.receiver, show && (page.active + 1 > 0));
    let mut remaining = 2u32;
    while remaining > 0 {
        let increment = match *editing {
            Some(target) => value >= target,
            None => false,
        };
        if increment {
            value += 1;
        }
        remaining -= 1;
    }
    let suffix = if value == count_when_equal + 2 {
        " items"
    } else {
        ""
    };
    select_length(suffix)
}

fn render_state(state: &State) -> u32 {
    render(&state.inputs, &state.editing)
}

pub fn observe(mode: u32) -> u32 {
    let value = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let show = mode == 1;
    let state = State {
        inputs: Inputs {
            model: Counter { value },
            receiver: Counter { value: 17 },
            show,
        },
        editing: Some(17),
    };
    render_state(&state)
}
