use crate::amounts::append;

// Reverse traversal over exactly the supplied prefix, including the
// check digit. Reject non-digits and prefixes shorter than two digits.
pub fn luhn(b: &[u8], mut end: u32) -> bool {
    if end < 2 {
        return false;
    }
    let mut total = 0u32;
    let mut double = false;
    while end > 0 {
        end -= 1;
        let c = b[end as usize] as u32;
        if c < 48 || c > 57 {
            return false;
        }
        let mut d = c - 48;
        if double {
            d += d;
            if d > 9 {
                d -= 9;
            }
        }
        total = (total + d) % 10;
        double = !double;
    }
    total == 0
}

// Streaming decimal modulus, with optional spaces between groups.
// The intermediate 10*r + d still needs to fit in u32.
pub fn residue(b: &[u8], seed: u32, modulus: u32) -> u32 {
    let mut r = seed % modulus;
    let mut i = 0u32;
    while (i as usize) < b.len() {
        let c = b[i as usize] as u32;
        if c != 32 {
            let d = c - 48;
            if d > 9 {
                panic!("not decimal");
            }
            r = append(r, d) % modulus;
        }
        i += 1;
    }
    r
}

// The final ISBN-10 check digit can also be X (10).
pub fn isbn(b: &[u8]) -> bool {
    let mut i = 0u32;
    let mut count = 0u32;
    let mut prefix = 0u32;
    let mut sum = 0u32;
    while (i as usize) < b.len() {
        let c = b[i as usize] as u32;
        i += 1;
        if c == 45 {
            continue;
        }
        if count == 10 {
            return false;
        }
        if count == 9 && c == 88 {
            prefix += 10;
        } else {
            if c < 48 || c > 57 {
                return false;
            }
            prefix += c - 48;
        }
        sum += prefix;
        count += 1;
    }
    count == 10 && sum % 11 == 0
}

// Read a sample 'back' slots before an exclusive cursor, then fold it
// into a bucket. The order of failures is observable in the reference.
pub fn bucket(b: &[u8], end: u32, back: u32, seed: u32, width: u32) -> u32 {
    (seed + b[(end - back) as usize] as u32) % width
}

// A Gregorian date at the supplied offset, YYYY-MM-DD, years 1..9999.
pub struct Date {
    pub year: u32,
    pub month: u32,
    pub day: u32,
    pub leap: bool,
}

pub fn date(b: &[u8], at: u32) -> Date {
    use crate::amounts::pair;
    let year = append(append(pair(b, at), 0), pair(b, at + 2));
    if year == 0 || b[(at + 4) as usize] != 45 {
        panic!("year");
    }
    let month = pair(b, at + 5);
    if month == 0 || month > 12 || b[(at + 7) as usize] != 45 {
        panic!("month");
    }
    let day = pair(b, at + 8);
    let leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
    let mut limit = 31u32;
    if month == 2 {
        limit = 28;
        if leap {
            limit += 1;
        }
    } else if month == 4 || month == 6 || month == 9 || month == 11 {
        limit = 30;
    }
    if day == 0 || day > limit {
        panic!("day");
    }
    Date {
        year,
        month,
        day,
        leap,
    }
}
