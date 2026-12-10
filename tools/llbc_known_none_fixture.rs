pub struct Saved {
    pub title: String,
}

fn add_one(value: u32) -> u32 {
    value + 1
}

pub fn absent(value: u32) -> u32 {
    let _absent: Option<Saved> = None;
    add_one(value)
}
