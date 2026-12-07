#[repr(u32)]
enum Mode {
    Start = 8,
    Pause = 2,
    Stop = 4_294_967_295,
}

impl Mode {
    const START: u32 = Self::Start as u32;
    const PAUSE: u32 = Self::Pause as u32;
    const STOP: u32 = Self::Stop as u32;

    fn code(self) -> u32 {
        self as u32
    }
}

pub fn register(stop: bool) -> u32 {
    let mode = if stop { Mode::Stop } else { Mode::Start };
    mode.code()
}

pub fn respond(code: u32) -> u32 {
    let mode = match code {
        Mode::START => Mode::Start,
        Mode::PAUSE => Mode::Pause,
        Mode::STOP => Mode::Stop,
        _ => return 17,
    };
    match mode {
        Mode::Start => 100,
        Mode::Pause | Mode::Stop => 200,
    }
}

pub fn respond_remapped(code: u32) -> u32 {
    let mode = match code {
        Mode::START => Mode::Pause,
        Mode::PAUSE => Mode::Start,
        Mode::STOP => Mode::Stop,
        _ => return 17,
    };
    match mode {
        Mode::Start => 100,
        Mode::Pause | Mode::Stop => 200,
    }
}

pub fn respond_checked(code: u32, amount: u32) -> u32 {
    let mode = match code {
        Mode::START => Mode::Start,
        Mode::PAUSE => Mode::Pause,
        Mode::STOP => Mode::Stop,
        _ => return 17,
    };
    let next = amount + 1;
    match mode {
        Mode::Start => next,
        Mode::Pause | Mode::Stop => 200,
    }
}

#[cfg(test)]
#[test]
fn u32_layout_and_codes() {
    assert_eq!(size_of::<Mode>(), size_of::<u32>());
    assert_eq!(align_of::<Mode>(), align_of::<u32>());
    assert_eq!(register(false), 8);
    assert_eq!(register(true), u32::MAX);
    assert_eq!(respond(8), 100);
    assert_eq!(respond(2), 200);
    assert_eq!(respond(u32::MAX), 200);
    assert_eq!(respond(0), 17);
    assert_eq!(respond_remapped(8), 200);
    assert_eq!(respond_remapped(2), 100);
    assert_eq!(respond_checked(8, 9), 10);
    assert_eq!(respond_checked(0, u32::MAX), 17);
}

#[cfg(test)]
#[test]
#[should_panic]
fn valid_code_checks_overflow_even_if_the_arm_ignores_the_result() {
    respond_checked(2, u32::MAX);
}
