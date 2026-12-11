// General Result<T, E> values, matches and the ? operator.

pub enum Fault {
    Empty,
    TooBig { limit: u32, got: u32 },
    Flag(bool),
}

pub struct Span {
    pub start: u32,
    pub end: u32,
}

pub fn checked_sub(a: u32, b: u32) -> Result<u32, u32> {
    if a < b { Err(b - a) } else { Ok(a - b) }
}

fn limit(value: u32, max: u32) -> Result<u32, Fault> {
    if value == 0 {
        Err(Fault::Empty)
    } else if value > max {
        Err(Fault::TooBig {
            limit: max,
            got: value,
        })
    } else {
        Ok(value)
    }
}

pub fn span(start: u32, len: u32, max: u32) -> Result<Span, Fault> {
    let len = limit(len, max)?;
    let end = start + len;
    let end = limit(end, max)?;
    Ok(Span { start, end })
}

pub fn chain(a: u32, b: u32, c: u32) -> Result<u32, u32> {
    let x = checked_sub(a, b)?;
    let y = checked_sub(x, c)?;
    Ok(x + y)
}

fn flag(on: bool) -> Result<(), Fault> {
    if on { Err(Fault::Flag(on)) } else { Ok(()) }
}

pub fn guarded(on: bool, a: u32, b: u32) -> Result<u32, Fault> {
    flag(on)?;
    let s = span(a, b, 100)?;
    Ok(s.end - s.start)
}

pub fn recover(a: u32, b: u32) -> u32 {
    match checked_sub(a, b) {
        Ok(0) => 100,
        Ok(n) => n,
        Err(missing) => missing + 1000,
    }
}

pub fn describe(start: u32, len: u32) -> u32 {
    match span(start, len, 50) {
        Ok(Span { start, end: 50 }) => start,
        Ok(s) => s.end,
        Err(Fault::Empty) => 1,
        Err(Fault::TooBig { got, .. }) => got + 2,
        Err(Fault::Flag(_)) => 3,
    }
}

pub fn nested(a: u32, b: u32) -> Result<Result<u32, bool>, u32> {
    let d = checked_sub(a, b)?;
    if d == 0 { Ok(Err(true)) } else { Ok(Ok(d)) }
}

pub struct Wide {
    pub code: u32,
}

impl From<u32> for Wide {
    fn from(code: u32) -> Self {
        Wide { code: code + 1 }
    }
}

pub fn widen(a: u32, b: u32) -> Result<u32, Wide> {
    let value = checked_sub(a, b)?;
    Ok(value)
}
