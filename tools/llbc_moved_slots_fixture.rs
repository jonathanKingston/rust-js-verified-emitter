pub struct Saved {
    pub count: u32,
    pub items: Vec<u32>,
}

fn fresh() -> Saved {
    Saved {
        count: 0,
        items: Vec::new(),
    }
}

fn open(present: bool, count: u32) -> Option<Saved> {
    if present {
        Some(with_count(count))
    } else {
        None
    }
}

fn with_count(count: u32) -> Saved {
    let mut result = fresh();
    result.count = count;
    result
}

fn increment(count: u32) -> Saved {
    with_count(count + 1)
}

pub fn select(present: bool, count: u32) -> Saved {
    let possible = open(present, count);
    let chosen = match possible {
        Some(saved) => saved,
        None => increment(count),
    };
    chosen
}
