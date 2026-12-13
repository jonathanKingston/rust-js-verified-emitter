pub fn word_last(n: &str, b: bool, e: u32) -> Result<String, u32> {
    if b { Ok(String::from(n)) } else { Err(e) }
}
pub fn word_middle(n: &str, e: u32, b: bool) -> Result<String, u32> {
    if b { Err(e) } else { Ok(String::from(n)) }
}
pub fn word_first(e: u32, b: bool, n: &str) -> Result<String, u32> {
    if b { Ok(String::from(n)) } else { Err(e) }
}
pub fn flag_last(e: u32, n: &str, b: bool) -> Result<String, u32> {
    if b { Err(e) } else { Ok(String::from(n)) }
}
pub fn flag_first(b: bool, n: &str, e: u32) -> Result<String, u32> {
    if b { Ok(String::from(n)) } else { Err(e) }
}
pub fn text_last(b: bool, e: u32, n: &str) -> Result<String, u32> {
    if b { Err(e) } else { Ok(String::from(n)) }
}
pub fn literal(n: &str, b: bool) -> Result<String, u32> {
    if b { Err(4) } else { Ok(String::from(n)) }
}
pub fn swapped(b: bool, n: &str) -> Result<String, u32> {
    if b { Ok(String::from(n)) } else { Err(9) }
}

#[cfg(native_oracle)]
fn main() {
    for n in ["", "a\0b", "😀", "e\u{301}"] {
        for b in [false, true] {
            for e in [0, 7, u32::MAX] {
                for (i, out) in [
                    word_last(n, b, e),
                    word_middle(n, e, b),
                    word_first(e, b, n),
                    flag_last(e, n, b),
                    flag_first(b, n, e),
                    text_last(b, e, n),
                    literal(n, b),
                    swapped(b, n),
                ]
                .into_iter()
                .enumerate()
                {
                    let bytes = n.as_bytes();
                    match out {
                        Ok(s) => println!("[{i},{bytes:?},{b},{e},true,{:?}]", s.as_bytes()),
                        Err(code) => println!("[{i},{bytes:?},{b},{e},false,{code}]"),
                    }
                }
            }
        }
    }
}
