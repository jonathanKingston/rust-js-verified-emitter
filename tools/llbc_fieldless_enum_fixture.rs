#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Filter {
    All = 0,
    Active = 8,
    Completed = u32::MAX,
}

pub fn code(active: bool) -> u32 {
    let filter = if active {
        Filter::Active
    } else {
        Filter::Completed
    };
    filter as u32
}

pub fn zero() -> u32 {
    Filter::All as u32
}

pub fn empty_filter() -> Filter {
    Filter::All
}

pub fn accepts_filter(filter: Filter) -> u32 {
    filter as u32
}
