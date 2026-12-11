//! Handwritten test adapter over the independent Rust source fixture.
#[path = "fixtures/aeneas-enum-constructor.rs"]
#[allow(dead_code)]
mod source;
fn main() {
    println!("{}", source::first() as u32);
    println!("{}", source::middle() as u32);
    println!("{}", source::last() as u32);
    let record = source::record();
    println!(
        "{{\"mode\":{},\"count\":{}}}",
        record.mode as u32, record.count
    );
    println!("{}", source::select(false) as u32);
    println!("{}", source::select(true) as u32);
}
