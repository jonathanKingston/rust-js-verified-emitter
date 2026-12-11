pub struct Saved {
    pub value: u32,
}
unsafe extern "Rust" {
    safe fn open_saved(key: &str) -> Option<Saved>;
}
pub struct Cell {
    pub value: u32,
}
#[repr(u32)]
#[derive(Clone, Copy)]
pub enum Mode {
    Idle = 0,
    Active = 7,
}
pub struct State {
    pub cell: Cell,
    pub stable: u32,
    #[allow(dead_code)] // Exercise the composite storage layout beside the live field.
    pub editing: Option<u32>,
    #[allow(dead_code)] // Use the fieldless tag layout of the containing record.
    pub mode: Mode,
}
impl Cell {
    fn change(&mut self, delta: u32) {
        self.value += delta;
    }
}
pub fn observe_and_update(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = State {
        cell: Cell { value: observed },
        stable: 0,
        editing: None,
        mode: Mode::Idle,
    };
    state.cell.change(delta);
    let _label = &*"mixed-slot";
    state.cell.value + state.stable
}

pub fn observe_owned(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => Cell { value: saved.value },
        None => Cell { value: 23 },
    };
    let forward = observed;
    let mut state = State {
        cell: forward,
        stable: 0,
        editing: Some(delta),
        mode: Mode::Active,
    };
    state.cell.change(delta);
    let _label = &*"mixed-slot";
    state.cell.value + state.stable
}

pub struct OwnedBuffer {
    pub value: u32,
    #[allow(dead_code)] // Keep a real standard Vec live on the exceptional edge.
    pub bytes: Vec<u32>,
}

impl OwnedBuffer {
    fn change(&mut self, delta: u32) {
        self.value += delta;
    }
}

pub fn observe_release(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = OwnedBuffer {
        value: observed,
        bytes: Vec::new(),
    };
    state.change(delta);
    state.value
}

unsafe extern "Rust" {
    safe fn text_word(text: &str) -> u32;
}

pub struct Word {
    pub value: u32,
}

fn load_word(text: &str) -> Word {
    Word {
        value: text_word(text),
    }
}

pub fn observe_text_helper(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = State {
        cell: Cell { value: observed },
        stable: 0,
        editing: None,
        mode: Mode::Idle,
    };
    state.cell.change(delta);
    let word = load_word("suffix-text");
    state.cell.value + word.value
}

fn prepare_append(text: &str) -> u32 {
    text_word(text)
}

pub struct ProjectedBuffer {
    pub value: Cell,
    pub bytes: Vec<u32>,
}

pub fn observe_vec_append(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = ProjectedBuffer {
        value: Cell { value: observed },
        bytes: Vec::new(),
    };
    state.value.change(delta);
    state.bytes.push(prepare_append("suffix-text"));
    state.value.value
}

pub struct SnapshotState {
    pub cell: Cell,
    pub stable: u32,
}

pub fn observe_snapshot(delta: u32) -> SnapshotState {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = SnapshotState {
        cell: Cell { value: observed },
        stable: 5,
    };
    state.cell.change(delta);
    state
}

pub fn observe_snapshot_vec(delta: u32) -> ProjectedBuffer {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let mut state = ProjectedBuffer {
        value: Cell { value: observed },
        bytes: Vec::new(),
    };
    state.value.change(delta);
    state.bytes.push(prepare_append("suffix-text"));
    state
}

fn read_shared(state: &Cell, delta: u32) -> u32 {
    state.value + delta
}

pub fn observe_readonly(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let state = Cell { value: observed };
    let borrowed = &state;
    read_shared(borrowed, delta)
}

unsafe extern "Rust" {
    safe fn read_host(raw: u32, label: &str, argument: u32) -> u32;
}

struct HostReceiver {
    raw: u32,
}

struct HostReceipt {
    value: u32,
}

impl HostReceiver {
    fn observe(&self, label: &str, argument: u32) -> HostReceipt {
        HostReceipt {
            value: read_host(self.raw, label, argument),
        }
    }
}

pub fn observe_readonly_host(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let receiver = HostReceiver { raw: observed };
    let argument = observed + delta;
    receiver.observe("leaf-text", argument).value
}

impl HostReceiver {
    fn observe_static(&self, label: &'static str, argument: u32) -> HostReceipt {
        HostReceipt {
            value: read_host(self.raw, label, argument),
        }
    }
}

pub fn observe_static_host(delta: u32) -> u32 {
    let observed = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let receiver = HostReceiver { raw: observed };
    let argument = observed + delta;
    receiver.observe_static("leaf-text", argument).value
}

fn count_editor_hits(cell: &Cell, editing: &Option<u32>) -> u32 {
    let mut hits = 0;
    let mut row = 0;
    while row < cell.value {
        let selected = match *editing {
            Some(id) => id == row,
            None => false,
        };
        if selected {
            hits += 1;
        }
        row += 1;
    }
    hits
}

fn observe_editor(state: &State) -> u32 {
    count_editor_hits(&state.cell, &state.editing)
}

pub fn observe_optional_editing(editing: u32) -> u32 {
    let count = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 2,
    };
    let state = State {
        cell: Cell { value: count },
        stable: 0,
        editing: Some(editing),
        mode: Mode::Idle,
    };
    observe_editor(&state)
}

pub fn observe_empty_editing(_: u32) -> u32 {
    let count = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 2,
    };
    let state = State {
        cell: Cell { value: count },
        stable: 0,
        editing: None,
        mode: Mode::Idle,
    };
    observe_editor(&state)
}

fn validate_conditional_cell(cell: &Cell) {
    let _validation = cell.value + 1;
}

fn apply_conditional(state: &State, save: bool) -> u32 {
    if save {
        validate_conditional_cell(&state.cell);
    }
    read_shared(&state.cell, 0)
}

pub fn observe_readonly_conditional(mode: u32) -> u32 {
    let count = match open_saved("wire-and-storage") {
        Some(saved) => saved.value,
        None => 23,
    };
    let state = State {
        cell: Cell { value: count },
        stable: 0,
        editing: None,
        mode: Mode::Idle,
    };
    let save = mode == 1;
    apply_conditional(&state, save)
}
