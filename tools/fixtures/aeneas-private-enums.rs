//! Fieldless enum parameters with explicit full-width discriminants.
#[repr(u32)]
pub enum Mode {
    Idle = 7,
    Busy = 2_147_483_649,
    Done = 4_294_967_295,
}

pub struct State {
    pub mode: Mode,
    pub ready: bool,
}

pub fn preserve(mode: Mode) -> Mode {
    mode
}

pub fn set_ready(state: &mut State, ready: bool) -> bool {
    let prior = state.ready;
    state.ready = ready;
    prior
}
