mod result_try;

use result_try::*;
use std::io::{self, BufRead};
use std::panic;

// The JSON each value lowers to in JavaScript.
fn fault_json(value: &Fault) -> String {
    match value {
        Fault::Empty => r#"{"$tag":"Empty"}"#.into(),
        Fault::TooBig { limit, got } => {
            format!(r#"{{"$tag":"TooBig","limit":{limit},"got":{got}}}"#)
        }
        Fault::Flag(on) => format!(r#"{{"$tag":"Flag","_0":{on}}}"#),
    }
}

fn result_json<T, E>(
    value: &Result<T, E>,
    ok: impl Fn(&T) -> String,
    err: impl Fn(&E) -> String,
) -> String {
    match value {
        Ok(value) => format!(r#"{{"ok":{}}}"#, ok(value)),
        Err(value) => format!(r#"{{"err":{}}}"#, err(value)),
    }
}

fn span_json(value: &Span) -> String {
    format!(r#"{{"start":{},"end":{}}}"#, value.start, value.end)
}

fn evaluate(operation: &str, args: &[&str]) -> String {
    let n = |index: usize| args[index].parse::<u32>().unwrap();
    let b = |index: usize| args[index] == "true";
    let number = |value: &u32| value.to_string();
    match operation {
        "checked_sub" => result_json(&checked_sub(n(0), n(1)), number, number),
        "span" => result_json(&span(n(0), n(1), n(2)), span_json, fault_json),
        "chain" => result_json(&chain(n(0), n(1), n(2)), number, number),
        "guarded" => result_json(&guarded(b(0), n(1), n(2)), number, fault_json),
        "recover" => recover(n(0), n(1)).to_string(),
        "describe" => describe(n(0), n(1)).to_string(),
        "widen" => result_json(&widen(n(0), n(1)), number, |wide| {
            format!(r#"{{"code":{}}}"#, wide.code)
        }),
        "nested" => result_json(
            &nested(n(0), n(1)),
            |inner| result_json(inner, number, |flag| flag.to_string()),
            number,
        ),
        _ => panic!("unknown operation {operation}"),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split(' ');
        let operation = words.next().unwrap().to_owned();
        let args: Vec<String> = words.map(str::to_owned).collect();
        let result = panic::catch_unwind(|| {
            let args: Vec<&str> = args.iter().map(String::as_str).collect();
            evaluate(&operation, &args)
        });
        println!("{}", result.unwrap_or_else(|_| "panic".into()));
    }
}
