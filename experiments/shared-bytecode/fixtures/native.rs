// Native oracle for calls made by the replay driver.
mod amounts;
mod cycles;
mod radix;
mod rle;

use std::io::{self, BufRead};

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut parts = line.split_ascii_whitespace();
        let key = parts.next().unwrap();
        let [a, c, d, e] = std::array::from_fn(|_| parts.next().unwrap().parse::<u32>().unwrap());
        let data: Vec<u8> = parts.map(|p| p.parse().unwrap()).collect();
        let b = data.as_slice();
        let read = |r: radix::Read| format!("{} {}", r.value, r.end);
        let result = std::panic::catch_unwind(|| match key {
            "decimal" => {
                let r = amounts::decimal(b, a);
                format!("{} {}", r.value, r.end)
            }
            "cents" => amounts::cents(b).to_string(),
            "clock" => {
                let r = amounts::clock(b, a);
                format!("{} {} {}", r.hours, r.minutes, r.seconds)
            }
            "intervals" => amounts::intervals(b).to_string(),
            "ledger" => {
                let r = amounts::ledger(b, a);
                format!("{} {} {}", r.closing, r.lowest, r.postings)
            }
            "offset" => {
                let r = amounts::offset(b, a);
                format!("{} {}", r.west as u8, r.minutes)
            }
            "luhn" => (cycles::luhn(b, a) as u8).to_string(),
            "residue" => cycles::residue(b, a, c).to_string(),
            "isbn" => (cycles::isbn(b) as u8).to_string(),
            "bucket" => cycles::bucket(b, a, c, d, e).to_string(),
            "date" => {
                let r = cycles::date(b, a);
                format!("{} {} {} {}", r.year, r.month, r.day, r.leap as u8)
            }
            "hex_chunk" => radix::hex_chunk(b, a).to_string(),
            "be_word" => radix::be_word(b, a).to_string(),
            "vlq" => read(radix::vlq(b, a)),
            "codepoint" => read(radix::codepoint(b, a)),
            "unicode_sum" => {
                let r = radix::unicode_sum(b, a);
                format!("{} {}", r.count, r.sum)
            }
            "run" => {
                let r = rle::run(b, a);
                format!("{} {} {} {}", r.count, r.level, r.end, r.dark as u8)
            }
            "run_pair" => {
                let r = rle::run_pair(b, a);
                format!("{} {} {}", r.pixels, r.end, r.same as u8)
            }
            "run_stats" => {
                let r = rle::run_stats(b, a);
                format!("{} {} {}", r.pixels, r.dark, r.changes)
            }
            "run_triple" => rle::run_triple(b, a).to_string(),
            "run_after" => rle::run_after(b, a).to_string(),
            _ => std::process::exit(2),
        });
        println!("{}", result.as_deref().unwrap_or("panic"));
    }
}
