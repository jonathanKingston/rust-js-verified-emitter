//! Handwritten native validation adapter, not compiler output or native32 evidence.
#[path = "llbc_u8_switch_bridge.rs"]
mod bridge;
#[path = "llbc_u8_switch_fixture.rs"]
mod fixture;
use std::io::{self, BufRead};
fn main() {
    for line in io::stdin().lock().lines() {
        let l = line.unwrap();
        let p: Vec<_> = l.split_whitespace().collect();
        let v = p[1].parse::<u32>().unwrap();
        let n = p.get(2).map_or(0, |v| v.parse::<u32>().unwrap());
        let out = match p[0] {
            "boundary" => fixture::boundary(u8::try_from(v).unwrap()) as u32,
            "grouped" => fixture::grouped(u8::try_from(v).unwrap()) as u32,
            "local" => fixture::local(u8::try_from(v).unwrap()) as u32,
            "returning" => fixture::returning(u8::try_from(v).unwrap()) as u32,
            "looping" => fixture::looping(u8::try_from(v).unwrap(), n) as u32,
            "byte_state" => fixture::byte_state(u8::try_from(v).unwrap(), n) as u32,
            "bridge" => bridge::bridge(v),
            _ => panic!("unknown fixture"),
        };
        println!("{out}");
    }
}
