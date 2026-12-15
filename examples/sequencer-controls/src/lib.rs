// Controls passed by the sequencer after input sanitization. For positive integers
// floor((a + floor(b/2))/b) rounds to nearest, with halfway values rounded up.
pub struct Timing {
    pub base: u32,
    pub delta: u32,
    pub phase: u32,
}

pub fn timing(bpm: u32, swing: u32, offbeat: bool) -> Timing {
    let base = (15_000_000 + bpm / 2) / bpm;
    let delta = (base * swing + 50) / 100;
    let phase = if offbeat { 1 } else { 0 };
    Timing { base, delta, phase }
}

pub fn seconds(micros: f64) -> f64 {
    micros / 1_000_000.0
}
