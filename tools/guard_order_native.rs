#[path = "guard_order.rs"]
mod fixture;
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for bytes in [vec![], vec![10], vec![35], vec![10, 35, 10]] {
        for ticks in [0, 0xfffffffc, 0xfffffffe, 0xffffffff] {
            match std::panic::catch_unwind(|| fixture::guard_order(&bytes, ticks)) {
                Ok(value) => println!("{value}"),
                Err(_) => println!("panic"),
            }
        }
    }
    for value in [0, 1, 0xfffffffe, 0xffffffff] {
        match std::panic::catch_unwind(|| fixture::comparison_order(value)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("panic"),
        }
    }
    for value in [0, 1, 0xfffffffe, 0xffffffff] {
        match std::panic::catch_unwind(|| fixture::false_only(value)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("panic"),
        }
    }
    for other in [vec![], vec![0], vec![10]] {
        match std::panic::catch_unwind(|| fixture::other_slice(&[0, 0], &other)) {
            Ok(value) => println!("{value}"),
            Err(_) => println!("panic"),
        }
    }
}
