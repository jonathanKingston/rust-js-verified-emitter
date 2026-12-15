mod text_maps;
use std::io::{self, BufRead};
use text_maps::*;

fn main() {
    let mut index = labels();
    let mut values = texts();
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split('\t');
        let key = parts.next().unwrap();
        let text = parts.next().unwrap();
        let n: u32 = parts.next().unwrap().parse().unwrap();
        let before = read(&index, key);
        let old = put(&mut index, key, n);
        let replaced = put_text(&mut values, key, text);
        let current = read_text(&values, key);
        let removed = if n % 3 == 0 {
            erase(&mut index, key)
        } else {
            None
        };
        println!(
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
            definitions(key, text),
            before.map_or("-".to_owned(), |x| x.to_string()),
            old.map_or("-".to_owned(), |x| x.to_string()),
            replaced.as_deref().unwrap_or("-"),
            current.as_deref().unwrap_or("-"),
            removed.map_or("-".to_owned(), |x| x.to_string()),
            count(&index),
            empty(&index)
        );
    }
}
