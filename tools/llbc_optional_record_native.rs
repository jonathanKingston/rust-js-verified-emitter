#[path = "llbc_optional_record_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};

fn main() {
    for input in io::stdin().lock().lines() {
        let input = input.unwrap();
        let fields: Vec<_> = input.split_whitespace().collect();
        let outcome = match fields.as_slice() {
            ["consume-drop", word] => fixture::consume_drop(word.parse().unwrap()),
            [flag, word] => fixture::read(flag.parse().unwrap(), word.parse().unwrap()),
            ["relay", flag, word] => {
                fixture::relay_read(flag.parse().unwrap(), word.parse().unwrap())
            }
            ["consume", flag, word] => {
                fixture::call_consume(flag.parse().unwrap(), word.parse().unwrap())
            }
            ["consume-loop", flag, word, steps] => fixture::loop_call_consume(
                flag.parse().unwrap(),
                word.parse().unwrap(),
                steps.parse().unwrap(),
            ),
            ["reassign", flag, word, steps] => fixture::loop_reassign(
                flag.parse().unwrap(),
                word.parse().unwrap(),
                steps.parse().unwrap(),
            ),
            ["loop", flag, word, steps] => fixture::loop_read(
                flag.parse().unwrap(),
                word.parse().unwrap(),
                steps.parse().unwrap(),
            ),
            ["revisit", flag, word, steps] => fixture::loop_none_revisits(
                flag.parse().unwrap(),
                word.parse().unwrap(),
                steps.parse().unwrap(),
            ),
            _ => unreachable!("invalid native fixture input"),
        };
        println!("{outcome}");
    }
}
