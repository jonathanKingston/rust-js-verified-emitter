pub fn isum(v: &Vec<i32>) -> i32 {
    v[0] + v[1]
}

pub fn idiff(v: &Vec<i32>, i: u32, j: u32) -> i32 {
    v[j as usize] - v[i as usize]
}

pub fn iprod(v: &Vec<i32>, i: u32) -> i32 {
    v[i as usize] * v[i as usize]
}

pub fn fsum(v: &Vec<f64>) -> f64 {
    v[0] + v[1]
}

pub fn fdiff(v: &Vec<f64>, i: u32, j: u32) -> f64 {
    v[j as usize] - v[i as usize]
}

pub fn fprod(v: &Vec<f64>, i: u32) -> f64 {
    v[i as usize] * v[i as usize]
}

#[cfg(native_oracle)]
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let signed = [i32::MIN, -46341, -1, 0, 1, i32::MAX];
    for x in signed {
        for y in signed {
            let v = vec![x, y];
            for i in 0..3 {
                let out = std::panic::catch_unwind(|| match i {
                    0 => isum(&v),
                    1 => idiff(&v, 0, 1),
                    _ => iprod(&v, 1),
                });
                let result = out.map_or_else(|_| "null".into(), |n| n.to_string());
                println!("[{i},{x},{y},{result}]");
            }
        }
    }
    let values = [
        -0.0,
        0.0,
        f64::from_bits(1),
        f64::MAX,
        -2.5,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(0x7ff8_0000_0000_0042),
    ];
    for x in values {
        for y in values {
            let v = vec![x, y];
            for (i, out) in [fsum(&v), fdiff(&v, 0, 1), fprod(&v, 1)]
                .into_iter()
                .enumerate()
            {
                println!(
                    "[{},\"{:016x}\",\"{:016x}\",\"{:016x}\"]",
                    i + 3,
                    x.to_bits(),
                    y.to_bits(),
                    out.to_bits()
                );
            }
        }
    }
}
