#[repr(u32)]
enum Mode {
    Start = 8,
    Pause = 0,
    Stop = u32::MAX,
}

impl TryFrom<u32> for Mode {
    type Error = ();

    fn try_from(code: u32) -> Result<Self, Self::Error> {
        match code {
            8 => Ok(Self::Start),
            0 => Ok(Self::Pause),
            u32::MAX => Ok(Self::Stop),
            _ => Err(()),
        }
    }
}

pub fn classify(code: u32) -> u32 {
    let Ok(mode) = Mode::try_from(code) else {
        return 17;
    };
    match mode {
        Mode::Start => 100,
        Mode::Pause | Mode::Stop => 200,
    }
}

#[repr(u32)]
enum Remapped {
    Start = 8,
    Stop = 0,
}

impl TryFrom<u32> for Remapped {
    type Error = ();

    fn try_from(code: u32) -> Result<Self, Self::Error> {
        match code {
            8 => Ok(Self::Stop),
            0 => Ok(Self::Start),
            _ => Err(check_rejection(code)),
        }
    }
}

fn check_rejection(code: u32) {
    if code == 99 {
        panic!("special rejection");
    }
}

pub fn remapped(code: u32) -> u32 {
    let Ok(mode) = Remapped::try_from(code) else {
        return 17;
    };
    match mode {
        Remapped::Start => 100,
        Remapped::Stop => 200,
    }
}

#[cfg(test)]
#[test]
fn numeric_tags_and_rejection() {
    assert_eq!(classify(8), 100);
    assert_eq!(classify(0), 200);
    assert_eq!(classify(u32::MAX), 200);
    assert_eq!(classify(1), 17);
    assert_eq!(remapped(8), 200);
    assert_eq!(remapped(0), 100);
    assert_eq!(remapped(1), 17);
}

#[cfg(test)]
#[test]
#[should_panic(expected = "special rejection")]
fn effect_in_try_from_is_preserved() {
    remapped(99);
}
