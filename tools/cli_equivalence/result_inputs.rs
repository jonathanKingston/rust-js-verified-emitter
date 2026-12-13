pub fn selected(input: Result<u32, bool>) -> u32 {
    match input {
        Ok(value) => value,
        Err(_) => 3,
    }
}

pub fn error_flag(input: Result<u32, bool>) -> bool {
    match input {
        Ok(_) => false,
        Err(flag) => flag,
    }
}

pub fn either(input: Result<u32, u32>) -> u32 {
    match input {
        Ok(value) => value,
        Err(other) => other,
    }
}

pub fn accepted(input: Result<bool, u32>) -> bool {
    match input {
        Ok(flag) => flag,
        Err(_) => true,
    }
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 3, 17, 0x8000_0000, u32::MAX] {
        for flag in [false, true] {
            println!(
                "[{n},{flag},{},{},{},{},{},{},{},{}]",
                selected(Ok(n)),
                selected(Err(flag)),
                error_flag(Ok(n)),
                error_flag(Err(flag)),
                either(Ok(n)),
                either(Err(n)),
                accepted(Ok(flag)),
                accepted(Err(n))
            );
        }
    }
}
