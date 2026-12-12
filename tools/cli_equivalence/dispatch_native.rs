#[path = "../llbc_dispatch_prefix_fixture.rs"]
mod fixture;
fn main() {
    for initial in [0, 7, u32::MAX] {
        for code in [0, 1, 2, 8, 13, 14, u32::MAX] {
            for raw in [0, 19, u32::MAX] {
                let mut input = fixture::Shelf { current: initial };
                fixture::receive(&mut input, code, raw);
                println!("[{initial},{code},{raw},{}]", input.current);
            }
        }
    }
}
