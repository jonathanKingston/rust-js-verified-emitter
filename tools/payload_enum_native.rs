mod payload_enum;

use payload_enum::*;
use std::io::{self, BufRead};
use std::panic;

// The JSON each value lowers to in JavaScript.
fn shape_json(value: &Shape) -> String {
    match value {
        Shape::Circle(r) => format!(r#"{{"$tag":"Circle","_0":{r}}}"#),
        Shape::Rect { w, h } => format!(r#"{{"$tag":"Rect","w":{w},"h":{h}}}"#),
        Shape::Empty => r#"{"$tag":"Empty"}"#.into(),
    }
}

fn light_json(value: &Light) -> &'static str {
    match value {
        Light::Red => r#"{"$tag":"Red"}"#,
        Light::Amber => r#"{"$tag":"Amber"}"#,
        Light::Green => r#"{"$tag":"Green"}"#,
    }
}

fn event_json(value: &Event) -> String {
    match value {
        Event::Draw(shape, flag) => {
            format!(
                r#"{{"$tag":"Draw","_0":{},"_1":{flag}}}"#,
                shape_json(shape)
            )
        }
        Event::Signal { light, after } => format!(
            r#"{{"$tag":"Signal","light":{},"after":{after}}}"#,
            light_json(light)
        ),
        Event::Quit => r#"{"$tag":"Quit"}"#.into(),
    }
}

fn evaluate(operation: &str, args: &[&str]) -> String {
    let n = |index: usize| args[index].parse::<u32>().unwrap();
    let b = |index: usize| args[index] == "true";
    match operation {
        "shape" => shape_json(&shape(n(0), n(1), n(2))),
        "event" => event_json(&event(n(0), n(1), n(2), b(3))),
        "perimeter" => perimeter(shape(n(0), n(1), n(2))).to_string(),
        "pair" => pair(shape(n(0), n(1), n(2)), shape(n(3), n(4), n(5))).to_string(),
        "score" => score(event(n(0), n(1), n(2), b(3))).to_string(),
        "tag" => {
            let tagged = tag(n(0), n(1), n(2));
            format!(
                r#"{{"id":{},"shape":{}}}"#,
                tagged.id,
                shape_json(&tagged.shape)
            )
        }
        "tagged_size" => tagged_size(n(0), n(1), n(2)).to_string(),
        "reshape" => shape_json(&reshape(shape(n(0), n(1), n(2)))),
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
