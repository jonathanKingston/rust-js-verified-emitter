#[path = "../src/update.rs"]
mod counter;

fn main() {
    for count in (0..=10).chain([11, 255, u32::MAX - 1, u32::MAX]) {
        for increment in [false, true] {
            println!("{count} {increment} {} {}", counter::update_count(count, increment),
                     counter::update_mut(count, increment));
        }
    }
}
