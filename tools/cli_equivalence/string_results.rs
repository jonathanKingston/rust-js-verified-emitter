pub fn copy_or_zero(value: &str, keep: bool) -> Result<String, u32> {
    if keep {
        Ok(String::from(value))
    } else {
        Err(0)
    }
}

pub fn copy_or_max(word: &str, flag: bool) -> Result<String, u32> {
    if flag {
        Ok(String::from(word))
    } else {
        Err(4294967295)
    }
}

pub fn keep_word(x: u32) -> u32 {
    x
}

#[cfg(native_oracle)]
fn main() {
    for text in ["", "a\0b", "é", "e\u{301}", "💚", "測試\n\"\\"] {
        for b in [false, true] {
            for (i, result) in [copy_or_zero(text, b), copy_or_max(text, b)]
                .into_iter()
                .enumerate()
            {
                let bytes = text.as_bytes();
                match result {
                    Ok(s) => println!("[{i},{bytes:?},{b},true,{:?}]", s.as_bytes()),
                    Err(e) => println!("[{i},{bytes:?},{b},false,{e}]"),
                }
            }
        }
    }
}
