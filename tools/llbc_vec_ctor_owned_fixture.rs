pub struct Owned {
    pub tag: u32,
    pub values: Vec<u32>,
}

pub struct Output {
    pub numbers: Vec<u32>,
    pub owned: Owned,
}

fn make_owned(tag: u32) -> Owned {
    Owned {
        tag,
        values: Vec::new(),
    }
}

pub fn make_output(tag: u32) -> Output {
    let owned = make_owned(tag);
    Output {
        numbers: Vec::new(),
        owned,
    }
}
