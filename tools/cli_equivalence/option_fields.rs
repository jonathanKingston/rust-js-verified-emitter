pub struct Row {
    pub n: Option<u32>,
}
pub struct Flags {
    pub enabled: Option<bool>,
    pub value: u32,
}
pub fn maybe(n: u32, on: bool) -> Row {
    Row {
        n: if on { Some(n) } else { None },
    }
}
pub fn flag(v: bool, clear: bool, n: u32) -> Flags {
    Flags {
        enabled: if clear { None } else { Some(v) },
        value: n,
    }
}
#[cfg(native_oracle)]
fn main() {
    fn optional<T: std::fmt::Display>(x: Option<T>) -> String {
        match x {
            Some(y) => format!("{{\"value\":{y}}}"),
            None => "null".into(),
        }
    }
    for n in [0, 1, 2, 3, 99, 1 << 31, u32::MAX - 1, u32::MAX] {
        for b in [false, true] {
            for x in [false, true] {
                let row = maybe(n, b);
                let flags = flag(x, b, n);
                println!(
                    "[{n},{b},{x},{{\"n\":{}}},{{\"enabled\":{},\"value\":{}}}]",
                    optional(row.n),
                    optional(flags.enabled),
                    flags.value
                );
            }
        }
    }
}
