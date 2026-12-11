pub fn owned_copy(text: &str) -> String {
    String::from(text)
}

pub fn inspect(owner: &String) -> bool {
    owner.as_str().is_empty()
}
