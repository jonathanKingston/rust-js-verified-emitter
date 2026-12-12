// The same callee can be exported or private in a selected module.
pub enum Reading {
    Value(u32),
    Missing,
}

pub fn consume(input: Reading) -> u32 {
    match input {
        Reading::Value(n) => n,
        Reading::Missing => 0,
    }
}

pub fn forward(input: Reading) -> u32 {
    consume(input)
}
