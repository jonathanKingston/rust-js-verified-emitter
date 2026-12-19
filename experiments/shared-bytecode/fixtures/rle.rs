// Grayscale run-length packets. A zero count is invalid.
pub struct Run {
    pub count: u32,
    pub level: u32,
    pub end: u32,
    pub dark: bool,
}

pub fn run(b: &[u8], at: u32) -> Run {
    let count = b[at as usize] as u32;
    if count == 0 {
        panic!("empty packet");
    }
    let level = b[(at + 1) as usize] as u32;
    Run {
        count,
        level,
        end: at + 2,
        dark: level < 128,
    }
}

pub struct Stats {
    pub pixels: u32,
    pub dark: u32,
    pub changes: u32,
}

pub fn run_stats(b: &[u8], initial: u32) -> Stats {
    let mut pixels = initial;
    let mut dark = 0u32;
    let mut changes = 0u32;
    let mut previous = 0u32;
    let mut i = 0u32;
    while (i as usize) < b.len() {
        let r = run(b, i);
        pixels += r.count;
        if r.dark {
            dark += r.count;
        }
        if i != 0 && previous != r.level {
            changes += 1;
        }
        previous = r.level;
        i = r.end;
    }
    Stats {
        pixels,
        dark,
        changes,
    }
}

pub struct Span {
    pub pixels: u32,
    pub end: u32,
    pub same: bool,
}

// Preserve a.count and a.level while run writes a second record.
pub fn run_pair(b: &[u8], at: u32) -> Span {
    let a = run(b, at);
    let z = run(b, a.end);
    Span {
        pixels: a.count + z.count,
        end: z.end,
        same: a.level == z.level,
    }
}

// Preserve a.count through a call that itself calls run twice.
pub fn run_triple(b: &[u8], at: u32) -> u32 {
    let a = run(b, at);
    let rest = run_pair(b, a.end);
    a.count + rest.pixels
}

// The first packet is still checked even though all fields are dead.
pub fn run_after(b: &[u8], at: u32) -> u32 {
    let _a = run(b, at);
    run(b, at + 2).level
}
