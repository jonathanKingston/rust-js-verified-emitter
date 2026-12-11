#[path = "llbc_known_none_fixture.rs"]
#[allow(dead_code)]
mod fixture;

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for number in [0, u32::MAX - 1, u32::MAX] {
        match std::panic::catch_unwind(|| fixture::absent(number)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("panic"),
        }
    }
}
