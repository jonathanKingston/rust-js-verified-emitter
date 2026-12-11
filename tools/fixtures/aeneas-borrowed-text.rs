pub fn control(choose: bool) -> u32 {
    if choose { 17 } else { 9 }
}

pub fn ignore_str(_input: &str) -> bool {
    true
}

pub fn trim_literal() -> bool {
    let _ = "  unchanged  ".trim();
    true
}

pub fn empty_literal() -> bool {
    "".is_empty()
}

pub fn make_owned() -> String {
    String::from("fresh text")
}

pub struct State {
    pub value: u32,
}

pub fn set_value(state: &mut State, value: u32) -> bool {
    state.value = value;
    true
}

pub fn is_empty(input: &str) -> bool {
    input.is_empty()
}

pub fn copy_text(input: &str) -> String {
    String::from(input)
}

pub fn trimmed(input: &str) -> String {
    String::from(input.trim())
}

pub fn trimmed_empty(input: &str) -> bool {
    input.trim().is_empty()
}
