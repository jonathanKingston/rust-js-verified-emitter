//! Independent host Rust control. This executable never claims native32 results.
#[path = "llbc_unsigned_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let words: Vec<_> = line.split_whitespace().collect();
        let size = |n: usize| words[n].parse::<usize>().unwrap();
        let word = |n: usize| words[n].parse::<u32>().unwrap();
        let byte = |n: usize| words[n].parse::<u8>().unwrap();
        let result = match words[0] {
            "byte" => fixture::byte(byte(1)).to_string(),
            "size" => fixture::size(size(1)).to_string(),
            "widen_byte" => fixture::widen_byte(byte(1)).to_string(),
            "widen_word" => fixture::widen_word(word(1)).to_string(),
            "narrow_byte" => fixture::narrow_byte(size(1)).to_string(),
            "narrow_word" => fixture::narrow_word(size(1)).to_string(),
            "byte_word" => fixture::byte_word(byte(1)).to_string(),
            "word_byte" => fixture::word_byte(word(1)).to_string(),
            "full_width" => fixture::full_width().to_string(),
            "eq_size" => fixture::eq_size(size(1), size(2)).to_string(),
            "ne_size" => fixture::ne_size(size(1), size(2)).to_string(),
            "lt_size" => fixture::lt_size(size(1), size(2)).to_string(),
            "le_size" => fixture::le_size(size(1), size(2)).to_string(),
            "gt_size" => fixture::gt_size(size(1), size(2)).to_string(),
            "ge_size" => fixture::ge_size(size(1), size(2)).to_string(),
            "select" => fixture::select(size(1), size(2), words[3].parse().unwrap()).to_string(),
            "called" => fixture::called(size(1)).to_string(),
            "snapshot" => {
                let r = fixture::snapshot(size(1), byte(2));
                format!(
                    "{{\"byte\":{},\"size\":{},\"low\":{}}}",
                    r.byte, r.size, r.low
                )
            }
            "rotate" => fixture::rotate(word(1), size(2), size(3)).to_string(),
            _ => panic!("unknown fixture"),
        };
        println!("{result}");
    }
}
