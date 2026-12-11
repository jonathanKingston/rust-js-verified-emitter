pub struct SavedTitle {
    pub title: String,
}

pub fn make() -> String {
    String::from("a\0\"\né😀")
}

pub fn into_record() -> SavedTitle {
    let title = make();
    SavedTitle { title }
}
