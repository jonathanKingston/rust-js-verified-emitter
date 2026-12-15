fn choose(value: u32, allowed: bool) -> Result<u32, bool> {
    if allowed { Ok(value) } else { Err(allowed) }
}

pub fn branch(value: u32, allowed: bool) -> u32 {
    match choose(value, allowed) {
        Ok(value) => value,
        Err(flag) => {
            if flag {
                1
            } else {
                27
            }
        }
    }
}

#[cfg(native_oracle)]
fn main() {
    for value in [0, 42, u32::MAX] {
        for allowed in [false, true] {
            println!("{value}\t{allowed}\t{}", branch(value, allowed));
        }
    }
}
