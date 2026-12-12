// Emit diagnostic argument rows and their independently evaluated Rust answers.
mod values;
use values::*;
fn arg<T: std::fmt::Display>(x: Option<T>) -> String {
    x.map_or_else(|| "none".into(), |n| format!("some:{n}"))
}
fn result<T: std::fmt::Display>(x: Option<T>) -> String {
    x.map_or_else(|| "null".into(), |n| format!("{{\"value\":{n}}}"))
}
fn main() {
    for (x, y) in [
        (None, None),
        (None, Some(1)),
        (Some(0), None),
        (Some(8), Some(12)),
    ] {
        println!("11 {} {}\t{}", arg(x), arg(y), cross(x, y));
    }
    for x in [
        None,
        Some(0),
        Some(1),
        Some(7),
        Some(2147483647),
        Some(u32::MAX),
    ] {
        let input = arg(x);
        println!("0 {input}\t{}", read(x));
        println!("4 {input}\t{}", has(x));
        println!("5 {input}\t{}", unused(x));
        if x.is_none_or(|n| n <= u32::MAX / 2) {
            println!("6 {input}\t{}", twice(x));
            println!("14 {input}\t{}", result(double(x)));
        }
        for y in [0, 1, 7, u32::MAX] {
            if x.is_none_or(|n| n <= u32::MAX - y) {
                println!("3 {input} {y}\t{}", add(x, y));
                if y < u32::MAX && x.is_none_or(|n| n < u32::MAX - y) {
                    println!("7 {input} {y}\t{}", late(x, y));
                }
            }
        }
        if let Some(n) = x {
            for flag in [false, true] {
                println!("10 {n} {flag}\t{}", result(some_u(n, flag)));
            }
        }
    }
    for x in [
        None,
        Some(0),
        Some(-1),
        Some(17),
        Some(i32::MIN),
        Some(i32::MAX),
    ] {
        println!("1 {}\t{}", arg(x), read_i(x));
        println!("13 {}\t{}", arg(x), is_present_i(x));
        println!("16 {}\t{}", arg(x), result(rebox(x)));
        if let Some(n) = x {
            println!("8 {n}\t{}", result(some(n)));
        }
    }
    for x in [None, Some(true), Some(false)] {
        println!("2 {}\t{}", arg(x), read_b(x));
        println!("12 {}\t{}", arg(x), is_present(x));
        println!("15 {}\t{}", arg(x), result(invert(x)));
        if let Some(n) = x {
            println!("9 {n}\t{}", result(some_b(n)));
        }
    }
}
