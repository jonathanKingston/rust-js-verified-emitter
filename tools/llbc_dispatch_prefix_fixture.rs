pub struct Shelf {
    pub current: u32,
}

struct Pulse {
    raw: u32,
}

impl Pulse {
    fn wrap(raw: u32) -> Self {
        Self { raw }
    }
}

#[repr(u32)]
enum Choice {
    Set = 2,
    Clear = 8,
    Recall = 13,
}

impl TryFrom<u32> for Choice {
    type Error = ();

    fn try_from(code: u32) -> Result<Self, Self::Error> {
        match code {
            2 => Ok(Self::Set),
            8 => Ok(Self::Clear),
            13 => Ok(Self::Recall),
            _ => Err(()),
        }
    }
}

fn save(shelf: &mut Shelf, pulse: &Pulse) {
    shelf.current = pulse.raw;
}

pub fn receive(shelf: &mut Shelf, code: u32, raw: u32) {
    let pulse = Pulse::wrap(raw);
    let Ok(choice) = Choice::try_from(code) else {
        return;
    };
    match choice {
        Choice::Set => save(shelf, &pulse),
        Choice::Clear => shelf.current = 0,
        Choice::Recall => shelf.current = pulse.raw,
    }
}

#[cfg(drop_pulse)]
impl Drop for Pulse {
    fn drop(&mut self) {
        self.raw = 0;
    }
}
