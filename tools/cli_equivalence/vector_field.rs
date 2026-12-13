pub struct Batch {
    pub numbers: Vec<u32>,
}

pub struct Flags {
    pub bits: Vec<bool>,
}

pub fn head(b: &Batch) -> u32 {
    b.numbers[0]
}

pub fn enabled(f: &Flags) -> bool {
    f.bits[1]
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 2, 17, 1 << 31, u32::MAX] {
        for b in [false, true] {
            let values = Batch {
                numbers: vec![n, 4],
            };
            let flags = Flags { bits: vec![!b, b] };
            println!("[{n},{b},{},{}]", head(&values), enabled(&flags));
        }
    }
}
