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
    model: Counter,
    receiver: Counter,
}

struct Page {
    active: u32,
}

fn view(model: &Counter) -> Page {
    Page {
        active: model.value,
    }
}

fn read(receiver: &Counter, active: bool) -> u32 {
    if active { receiver.value } else { 0 }
}

fn select_length(text: &str) -> u32 {
    text_word(text)
}

fn render(state: &State, show: bool) -> u32 {
    let page = view(&state.model);
    let value = read(&state.receiver, show && (page.active + 1 > 0));
    let suffix = if value == 0 { "" } else { " items" };
    select_length(suffix)
}

pub fn observe(mode: u32) -> u32 {
    let value = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let state = State {
        model: Counter { value },
        receiver: Counter { value: 17 },
    };
    let show = mode == 1;
    render(&state, show)
}
