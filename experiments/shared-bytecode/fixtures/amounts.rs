// Strict decimal fields on byte slices. All arithmetic is checked u32.
pub struct Field {
    pub value: u32,
    pub end: u32,
}

fn digit(c: u32) -> u32 {
    let d = c - 48;
    if d > 9 {
        panic!("not decimal");
    }
    d
}

pub fn append(n: u32, d: u32) -> u32 {
    let two = n + n;
    let four = two + two;
    let eight = four + four;
    eight + two + d
}

// Require one or more digits. Stop just before the first non-digit.
pub fn decimal(b: &[u8], start: u32) -> Field {
    let mut value = digit(b[start as usize] as u32);
    let mut end = start + 1;
    while (end as usize) < b.len() {
        let c = b[end as usize] as u32;
        if c < 48 || c > 57 {
            break;
        }
        value = append(value, c - 48);
        end += 1;
    }
    Field { value, end }
}

pub fn pair(b: &[u8], at: u32) -> u32 {
    let tens = digit(b[at as usize] as u32);
    append(tens, digit(b[(at + 1) as usize] as u32))
}

// Exact fractional precision, no sign and no trailing characters.
pub fn cents(b: &[u8]) -> u32 {
    let n = decimal(b, 0);
    if b[n.end as usize] != 46 {
        panic!("missing decimal point");
    }
    let part = pair(b, n.end + 1);
    if ((n.end + 3) as usize) < b.len() {
        panic!("suffix");
    }
    append(append(n.value, 0), part)
}

pub struct Time {
    pub hours: u32,
    pub minutes: u32,
    pub seconds: u32,
}

pub fn clock(b: &[u8], at: u32) -> Time {
    let hours = pair(b, at);
    if hours > 23 || b[(at + 2) as usize] != 58 {
        panic!("hours");
    }
    let minutes = pair(b, at + 3);
    if minutes > 59 || b[(at + 5) as usize] != 58 {
        panic!("minutes");
    }
    let seconds = pair(b, at + 6);
    if seconds > 59 {
        panic!("seconds");
    }
    Time {
        hours,
        minutes,
        seconds,
    }
}

// Comma-separated non-empty inclusive intervals, for example 1-4,9-9.
// Count overlaps each time they occur.
pub fn intervals(b: &[u8]) -> u32 {
    let mut total = 0u32;
    let mut i = 0u32;
    loop {
        let low = decimal(b, i);
        if b[low.end as usize] != 45 {
            panic!("expected -");
        }
        let high = decimal(b, low.end + 1);
        total += (high.value - low.value) + 1;
        if !((high.end as usize) < b.len()) {
            return total;
        }
        if b[high.end as usize] != 44 {
            panic!("expected ,");
        }
        i = high.end + 1;
    }
}

// Strict comma-separated debits and credits in minor currency units.
// Report the lowest balance as well as the closing balance.
pub struct Account {
    pub closing: u32,
    pub lowest: u32,
    pub postings: u32,
}

pub fn ledger(b: &[u8], opening: u32) -> Account {
    let mut closing = opening;
    let mut lowest = opening;
    let mut postings = 0u32;
    let mut i = 0u32;
    loop {
        let sign = b[i as usize];
        let amount = decimal(b, i + 1);
        if sign == 45 {
            closing -= amount.value;
            if closing < lowest {
                lowest = closing;
            }
        } else if sign == 43 {
            closing += amount.value;
        } else {
            panic!("missing sign");
        }
        postings += 1;
        if !((amount.end as usize) < b.len()) {
            break;
        }
        if b[amount.end as usize] != 44 {
            panic!("separator");
        }
        i = amount.end + 1;
    }
    Account {
        closing,
        lowest,
        postings,
    }
}

// A numeric offset of the form +HH:MM or -HH:MM, at most 14 hours.
pub struct Offset {
    pub west: bool,
    pub minutes: u32,
}

pub fn offset(b: &[u8], at: u32) -> Offset {
    let sign = b[at as usize];
    if sign != 43 && sign != 45 {
        panic!("missing sign");
    }
    let hours = pair(b, at + 1);
    if hours > 14 || b[(at + 3) as usize] != 58 {
        panic!("hours");
    }
    let m = pair(b, at + 4);
    if m > 59 || (hours == 14 && m != 0) {
        panic!("minutes");
    }
    let twice = hours + hours;
    let six = twice + twice + twice;
    Offset {
        west: sign == 45,
        minutes: append(six, m),
    }
}
