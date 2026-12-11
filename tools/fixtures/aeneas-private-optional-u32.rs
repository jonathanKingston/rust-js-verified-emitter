//! Genuine optional u32 values from Rust, including a private update result.
pub struct Editing {
    pub editing: Option<u32>,
    pub dirty: bool,
}

pub fn absent() -> Option<u32> {
    None
}

pub fn zero() -> Option<u32> {
    Some(0)
}

pub fn maximum() -> Option<u32> {
    Some(4_294_967_295)
}

pub fn preserve(value: Option<u32>) -> Option<u32> {
    value
}

pub fn set_editing(state: &mut Editing, id: u32) -> Option<u32> {
    let old = state.editing;
    state.editing = Some(id);
    old
}

#[inline(never)]
fn wrap(id: u32) -> Option<u32> {
    Some(id)
}

pub fn from_callee(id: u32) -> Option<u32> {
    wrap(id)
}

pub fn unsupported_match(value: Option<u32>) -> u32 {
    match value {
        None => 17,
        Some(id) => id,
    }
}

pub fn unsupported_byte(value: u8) -> Option<u8> {
    Some(value)
}
