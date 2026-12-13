pub fn choose<'a>(a: &'a str, b: &'a str, s: bool) -> &'a str {
    if s { a } else { b }
}

pub fn swap<'arg>(x: &'arg str, flag: bool, y: &'arg str) -> &'arg str {
    if flag { y } else { x }
}

pub fn first<'key>(test: bool, one: &'key str, two: &'key str) -> &'key str {
    if test { one } else { two }
}

#[allow(clippy::if_same_then_else)]
pub fn repeat<'a>(a: &'a str, _b: &'a str, s: bool) -> &'a str {
    if s { a } else { a }
}

#[cfg(native_oracle)]
fn main() {
    for left in ["", "a", "🍂\0", "e\u{301}", "\u{feff}"] {
        for right in ["é", "b", "　", "走", "\0"] {
            for test in [false, true] {
                let row = [
                    left,
                    right,
                    choose(left, right, test),
                    swap(left, test, right),
                    first(test, left, right),
                    repeat(left, right, test),
                ];
                println!("[{test},{:?}]", row.map(str::as_bytes));
            }
        }
    }
}
