struct Entry {
    _value: u32,
}

struct Owner {
    side: u32,
    entries: Vec<Entry>,
}

#[inline(never)]
fn prepare(value: u32) -> Entry {
    Entry { _value: value }
}

pub fn append(value: u32) -> u32 {
    let mut owner = Owner {
        side: 17,
        entries: Vec::new(),
    };
    owner.entries.push(prepare(value));
    owner.side
}

pub fn direct(value: u32) -> u32 {
    let mut values = Vec::new();
    values.push(value);
    value
}

pub fn through_reference(owner: &mut Vec<u32>, value: u32) {
    owner.push(value);
}

pub fn touched_owner(value: u32) -> u32 {
    let mut owner = Owner {
        side: value,
        entries: Vec::new(),
    };
    owner.entries.push(prepare(owner.side));
    value
}

fn touch_side(side: &mut u32) {
    *side += 1;
}
fn inspect_owner(owner: &Owner) -> u32 {
    owner.side
}

pub fn audited(value: u32) -> u32 {
    let mut owner = Owner {
        side: 17,
        entries: Vec::new(),
    };
    owner.entries.push(prepare(value));
    touch_side(&mut owner.side);
    let observed = inspect_owner(&owner);
    owner.entries.push(prepare(observed));
    observed
}

fn from_parameter(entries: Vec<Entry>, value: u32) -> u32 {
    let mut owner = Owner { side: 17, entries };
    owner.entries.push(prepare(value));
    owner.side
}
