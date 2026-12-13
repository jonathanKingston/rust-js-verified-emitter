// Both calls observe a live receiver, including repeated indices.
pub fn sum(v: &Vec<u32>) -> u32 {
    v[0] + v[1]
}

pub fn twice(v: &Vec<u32>) -> u32 {
    v[1] + v[1]
}

pub fn difference(v: &Vec<u32>) -> u32 {
    v[2] - v[0]
}

pub fn product(v: &Vec<u32>) -> u32 {
    v[0] * v[1]
}

pub fn square(v: &Vec<u32>) -> u32 {
    v[1] * v[1]
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    for x in [0u32, 1, 10, u32::MAX] {
        for y in [1u32, 99, u32::MAX] {
            for v in [vec![], vec![x], vec![x, y], vec![x, y, y]] {
                for (id, f) in [sum, twice, difference, product, square]
                    .into_iter()
                    .enumerate()
                {
                    match std::panic::catch_unwind(|| f(&v)) {
                        Ok(out) => println!("[{id},{v:?},{out}]"),
                        Err(_) => println!("[{id},{v:?},null]"),
                    }
                }
            }
        }
    }
}
