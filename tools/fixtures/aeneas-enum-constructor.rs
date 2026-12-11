// Independent causal fixture; the TodoMVC constructor is tested from src/todo.rs.
#[repr(u32)]
#[derive(Clone, Copy)]
pub enum Mode {
    First = 7,
    Middle = 42,
    Last = 4_294_967_295,
}
pub struct Record {
    pub mode: Mode,
    pub count: u32,
}
pub fn first() -> Mode {
    Mode::First
}
pub fn middle() -> Mode {
    Mode::Middle
}
pub fn last() -> Mode {
    Mode::Last
}
pub fn record() -> Record {
    Record {
        mode: Mode::Middle,
        count: 9,
    }
}
pub fn select(flag: bool) -> Mode {
    if flag {
        Mode::First
    } else {
        Mode::Last
    }
}
pub fn parameter(value: Mode) -> u32 {
    value as u32
}
pub fn record_parameter(value: Record) -> u32 {
    value.count
}
pub enum Payload {
    None,
    Some(u32),
}
pub fn payload() -> Payload {
    Payload::Some(1)
}
pub enum Generic<T> {
    None,
    Some(T),
}
pub fn generic() -> Generic<u32> {
    Generic::None
}
