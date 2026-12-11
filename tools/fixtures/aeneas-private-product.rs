//! Extracted value-result controls for an actual Rust mutable receiver.

pub struct ScalarState {
    pub value: u32,
}

pub struct Observation {
    pub changed: bool,
    pub value: u32,
}

pub fn adjust(state: &mut ScalarState, replacement: u32, accept: bool) -> bool {
    if accept {
        state.value = replacement;
        true
    } else {
        false
    }
}

pub fn observe_adjust(value: u32, replacement: u32, accept: bool) -> Observation {
    let mut local = ScalarState { value };
    let changed = adjust(&mut local, replacement, accept);
    Observation {
        changed,
        value: local.value,
    }
}

pub fn overwrite_and_add(state: &mut ScalarState, replacement: u32, increment: u32) -> u32 {
    state.value = replacement;
    replacement + increment
}

pub struct VectorState {
    pub items: Vec<u32>,
    pub enabled: bool,
}

pub fn adjust_vector(state: &mut VectorState, enabled: bool) -> bool {
    let previous = state.enabled;
    state.enabled = enabled;
    previous
}

#[repr(u32)]
pub enum Mode {
    Off = 7,
    On = 31,
}

pub struct EnumState {
    pub mode: Mode,
    pub enabled: bool,
}

pub fn adjust_enum(state: &mut EnumState, enabled: bool) -> bool {
    let previous = state.enabled;
    state.enabled = enabled;
    previous
}

pub fn product_parameter(input: (u32, bool)) -> u32 {
    input.0
}
