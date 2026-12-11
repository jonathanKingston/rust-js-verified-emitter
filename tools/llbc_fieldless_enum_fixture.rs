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

#[repr(u32)]
pub enum OwnedAction {
    Zero = 0,
    Select = 8,
    End = 4_294_967_295,
}

impl OwnedAction {
    fn discriminant(self) -> u32 {
        self as u32
    }
}

pub fn owned_method(value: u32) -> u32 {
    let action = if value == 0 {
        OwnedAction::Zero
    } else if value == 1 {
        OwnedAction::Select
    } else {
        OwnedAction::End
    };
    action.discriminant()
}

fn consume(action: OwnedAction) -> u32 {
    action as u32
}

pub fn owned_free(active: bool) -> u32 {
    let action = if active {
        OwnedAction::Select
    } else {
        OwnedAction::End
    };
    consume(action)
}

pub fn owned_zero() -> OwnedAction {
    OwnedAction::Zero
}

fn borrowed(action: &OwnedAction) -> bool {
    matches!(action, OwnedAction::Zero)
}

pub fn borrowed_owned() -> bool {
    let action = OwnedAction::Zero;
    borrowed(&action)
}

#[repr(u32)]
pub enum HasDrop {
    First = 0,
    Second = 13,
}

impl Drop for HasDrop {
    fn drop(&mut self) {}
}

pub fn refuse_drop() -> HasDrop {
    HasDrop::First
}

pub fn dispatch(selector: u32) -> u32 {
    let filter = match selector {
        0 => Filter::All,
        1 => Filter::Active,
        _ => Filter::Completed,
    };
    match filter {
        Filter::All | Filter::Completed => 23,
        Filter::Active => 71,
    }
}
