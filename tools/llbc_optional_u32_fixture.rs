pub struct Owned {
    pub editing: Option<u32>,
}

pub fn owned_editing() -> Owned {
    Owned { editing: None }
}

pub fn owned_zero() -> Owned {
    Owned { editing: Some(0) }
}

pub fn owned_max() -> Owned {
    Owned {
        editing: Some(4_294_967_295),
    }
}

pub fn owned_some(value: u32) -> Owned {
    Owned {
        editing: Some(value),
    }
}

pub fn bare_output() -> Option<u32> {
    None
}

pub fn bare_input(_value: Option<u32>) -> bool {
    true
}

pub fn unsupported_bool() -> Option<bool> {
    None
}

pub fn unsupported_usize() -> Option<usize> {
    None
}

pub fn unsupported_ref() -> Option<&'static u32> {
    None
}
