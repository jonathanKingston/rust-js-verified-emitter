// Positional decoding. The LLBC reader admits checked addition but
// does not expose multiplication or shifts. Each helper has one base.
fn nibble(x: u32, y: u32) -> u32 {
    let a = x + x;
    let b = a + a;
    let c = b + b;
    (c + c) + y
}

fn sextet(x: u32, y: u32) -> u32 {
    let a = x + x;
    let b = a + a;
    let c = b + b;
    let d = c + c;
    let e = d + d;
    (e + e) + y
}

fn septet(x: u32, y: u32) -> u32 {
    let a = x + x;
    let b = a + a;
    let c = b + b;
    let d = c + c;
    let e = d + d;
    let f = e + e;
    (f + f) + y
}

fn octet(x: u32, y: u32) -> u32 {
    let a = x + x;
    let b = a + a;
    let c = b + b;
    let d = c + c;
    let e = d + d;
    let f = e + e;
    let g = f + f;
    (g + g) + y
}

// Consume a chunk of ASCII hex digits. Empty chunks keep the seed.
pub fn hex_chunk(b: &[u8], seed: u32) -> u32 {
    let mut n = seed;
    let mut i = 0u32;
    while (i as usize) < b.len() {
        let c = b[i as usize] as u32;
        let digit;
        if c > 47 && c < 58 {
            digit = c - 48;
        } else if c > 64 && c < 71 {
            digit = c - 55;
        } else if c > 96 && c < 103 {
            digit = c - 87;
        } else {
            panic!("digit");
        }
        n = nibble(n, digit);
        i += 1;
    }
    n
}

pub fn be_word(b: &[u8], at: u32) -> u32 {
    let mut n = b[at as usize] as u32;
    n = octet(n, b[(at + 1) as usize] as u32);
    n = octet(n, b[(at + 2) as usize] as u32);
    octet(n, b[(at + 3) as usize] as u32)
}

pub struct Read {
    pub value: u32,
    pub end: u32,
}

// Big-endian unsigned VLQ with a canonical first group.
pub fn vlq(b: &[u8], at: u32) -> Read {
    let mut value = 0u32;
    let mut end = at;
    loop {
        let c = b[end as usize] as u32;
        if end == at && c == 128 {
            panic!("leading zero group");
        }
        end += 1;
        if c < 128 {
            value = septet(value, c);
            break;
        }
        value = septet(value, c - 128);
    }
    Read { value, end }
}

// Read exactly one Unicode scalar, leaving later bytes unexamined.
pub fn codepoint(b: &[u8], at: u32) -> Read {
    let first = b[at as usize] as u32;
    let mut end = at + 1;
    let mut value;
    let mut extra;
    let min;
    if first < 128 {
        value = first;
        extra = 0u32;
        min = 0u32;
    } else if first > 193 && first < 224 {
        value = first - 192;
        extra = 1;
        min = 128;
    } else if first > 223 && first < 240 {
        value = first - 224;
        extra = 2;
        min = 2048;
    } else if first > 239 && first < 245 {
        value = first - 240;
        extra = 3;
        min = 65536;
    } else {
        panic!("start");
    }
    while extra > 0 {
        let c = b[end as usize] as u32;
        if c < 128 || c > 191 {
            panic!("continuation");
        }
        value = sextet(value, c - 128);
        extra -= 1;
        end += 1;
    }
    if value < min || value > 1114111 || (value > 55295 && value < 57344) {
        panic!("scalar");
    }
    Read { value, end }
}

pub struct Totals {
    pub count: u32,
    pub sum: u32,
}

pub fn unicode_sum(b: &[u8], seed: u32) -> Totals {
    let mut sum = seed;
    let mut count = 0u32;
    let mut i = 0u32;
    while (i as usize) < b.len() {
        let item = codepoint(b, i);
        sum += item.value;
        count += 1;
        i = item.end;
    }
    Totals { count, sum }
}
