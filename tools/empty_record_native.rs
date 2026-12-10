#[path = "empty_record_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let args: Vec<_> = line.split_whitespace().collect();
        let result = std::panic::catch_unwind(|| match args[0] {
            "empty" => {
                fixture::empty();
                "{}".to_string()
            }
            "other" => {
                fixture::other();
                "{}".to_string()
            }
            "empty_alias" => {
                fixture::empty_alias();
                "{}".to_string()
            }
            "unit" => {
                fixture::unit();
                "unit".to_string()
            }
            "unit_alias" => {
                fixture::unit_alias();
                "unit".to_string()
            }
            "sequence" => {
                fixture::sequence(args[1].parse().unwrap());
                "{}".to_string()
            }
            "choose" => {
                let value = fixture::choose(args[1].parse().unwrap(), args[2].parse().unwrap());
                let fixture::Empty {} = value.empty;
                let fixture::OtherEmpty {} = value.other;
                format!(
                    "{{\"empty\":{{}},\"other\":{{}},\"value\":{}}}",
                    value.value
                )
            }
            _ => panic!("unknown native empty-record operation"),
        });
        println!("{}", result.unwrap_or_else(|_| "panic".to_string()));
    }
}
