pub struct Input {
    pub first: u32,
}
struct Search {
    raw: u32,
}
struct Selection {
    raw: u32,
}

unsafe extern "Rust" {
    safe fn open_input(key: &str) -> Option<Input>;
    safe fn lookup(input: u32) -> u32;
    safe fn successor(input: u32) -> u32;
    safe fn detach(input: u32);
}

fn from_raw(raw: u32) -> Option<Selection> {
    if raw == 0 {
        None
    } else {
        Some(Selection { raw })
    }
}

impl Search {
    fn child(&self) -> Option<Selection> {
        from_raw(lookup(self.raw))
    }
}

impl Selection {
    fn next(&self) -> Option<Selection> {
        from_raw(successor(self.raw))
    }

    fn remove(&self) {
        detach(self.raw);
    }
}

fn cleanup(mut candidate: Option<Selection>) {
    loop {
        match candidate {
            Some(current) => {
                candidate = current.next();
                current.remove();
            }
            None => break,
        }
    }
}

fn inspect(parent: &Search) -> u32 {
    let candidate = parent.child();
    cleanup(candidate);
    parent.raw
}

pub fn observe() -> u32 {
    let raw = match open_input("fixture") {
        Some(input) => input.first,
        None => 71,
    };
    let search = Search { raw };
    inspect(&search)
}
