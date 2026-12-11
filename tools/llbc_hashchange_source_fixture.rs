unsafe extern "Rust" {
    safe fn get_owned_text() -> String;
    safe fn equal_text(left: &str, right: &str) -> bool;
}

fn read_owned() -> String {
    get_owned_text()
}

fn same_text(left: &str, right: &str) -> bool {
    equal_text(left, right)
}

#[derive(Clone, Copy)]
#[repr(u32)]
enum Filter {
    All,
    Active,
    Completed,
}

struct Model {
    stamp: u32,
    filter: Filter,
}

fn set_filter(model: &mut Model, filter: Filter) {
    model.filter = filter;
}

fn route(model: &mut Model) {
    let text = read_owned();
    let view = text.as_str();
    let filter = if same_text(view, "#/active") {
        Filter::Active
    } else if same_text(view, "#/completed") {
        Filter::Completed
    } else {
        Filter::All
    };
    set_filter(model, filter);
}

pub struct Frame {
    model: Model,
    editing: Option<u32>,
}

struct Signal {
    raw: u32,
}

impl Signal {
    fn wrap(raw: u32) -> Self {
        Self { raw }
    }
}

#[repr(u32)]
enum Choice {
    Set = 1,
    Route = 6,
}

impl TryFrom<u32> for Choice {
    type Error = ();
    fn try_from(code: u32) -> Result<Self, Self::Error> {
        match code {
            1 => Ok(Self::Set),
            6 => Ok(Self::Route),
            _ => Err(()),
        }
    }
}

fn apply(frame: &Frame, save: bool) {
    std::hint::black_box(frame.model.stamp);
    std::hint::black_box(save);
}

pub fn on_event(frame: &mut Frame, code: u32, handle: u32) {
    let signal = Signal::wrap(handle);
    let Ok(choice) = Choice::try_from(code) else {
        return;
    };
    match choice {
        Choice::Set => frame.model.stamp = signal.raw,
        Choice::Route => {
            frame.editing = None;
            route(&mut frame.model);
            apply(frame, false);
        }
    }
}
