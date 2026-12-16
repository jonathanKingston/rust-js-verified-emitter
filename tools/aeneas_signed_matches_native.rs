#[path = "select_signed.rs"]
mod original;
fn main() {
    for input in [i32::MIN, i32::MIN + 1, -2, -1, 0, 1, 2, i32::MAX - 1, i32::MAX] {
        println!("[{input},{}]", original::select_signed(input));
    }
}
