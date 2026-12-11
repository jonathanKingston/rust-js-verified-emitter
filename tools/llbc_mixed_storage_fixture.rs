pub struct Saved {
    pub value: u32,
}
unsafe extern "Rust" {
    safe fn open_saved(key: &str) -> Option<Saved>;
}
pub struct Cell {
    pub value: u32,
}
pub struct State {
    pub cell: Cell,
    pub stable: u32,
    #[allow(dead_code)] // Exercise the composite storage layout beside the live field.
    pub editing: Option<u32>,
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
    };
    state.cell.change(delta);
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
    };
    state.cell.change(delta);
    state.cell.value + state.stable
}
