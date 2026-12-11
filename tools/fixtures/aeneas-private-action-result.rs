//! Rust's returned Result, including ordinary conversion failure and wide tags.
#[repr(u32)]
pub enum Mode {
    Open = 7,
    Close = 2_147_483_649,
    Reset = 4_294_967_295,
}

#[inline(never)]
pub fn convert(code: u32) -> Result<Mode, ()> {
    match code {
        7 => Ok(Mode::Open),
        2_147_483_649 => Ok(Mode::Close),
        4_294_967_295 => Ok(Mode::Reset),
        _ => Err(()),
    }
}

pub fn forward(code: u32) -> Result<Mode, ()> {
    convert(code)
}

pub fn wrap(mode: Mode) -> Result<Mode, ()> {
    Ok(mode)
}

pub fn accepts(code: u32) -> bool {
    match convert(code) {
        Ok(_) => true,
        Err(()) => false,
    }
}

#[inline(never)]
pub fn checked_convert(code: u32, offset: u32) -> Result<Mode, ()> {
    convert(code + offset)
}

pub fn select(code: u32, offset: u32, fallback: Mode) -> Mode {
    match checked_convert(code, offset) {
        Ok(mode) => mode,
        Err(()) => fallback,
    }
}

#[inline(never)]
pub fn open_mode(value: u32) -> u32 {
    value + 1
}

#[inline(never)]
pub fn reset_mode(value: u32) -> u32 {
    value - 1
}

pub fn dispatch(code: u32, offset: u32, value: u32) -> u32 {
    match checked_convert(code, offset) {
        Ok(mode) => match mode {
            Mode::Reset => reset_mode(value),
            Mode::Open => open_mode(value),
            Mode::Close => value,
        },
        Err(()) => value,
    }
}

pub fn fieldless(mode: Mode) -> u32 {
    match mode {
        Mode::Reset => 3,
        Mode::Open => 1,
        Mode::Close => 2,
    }
}

pub fn unsupported_parameter(value: Result<Mode, ()>) -> Result<Mode, ()> {
    value
}

pub fn unsupported_error() -> Result<Mode, u8> {
    Err(0)
}

pub fn unsupported_success() -> Result<u32, ()> {
    Ok(7)
}
