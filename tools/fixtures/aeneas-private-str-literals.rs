#[inline(never)]
pub fn pass(input: &str) -> &str {
    input
}

pub fn borrowed_literal() -> String {
    String::from(pass("hé\"\\\0🙂"))
}

pub fn empty_literal() -> bool {
    pass("").is_empty()
}
