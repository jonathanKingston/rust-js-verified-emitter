pub fn first(v: &Vec<u32>, i: u32) -> u32 {
    v[i as usize] + v[1]
}
pub fn second(v: &Vec<u32>, i: u32) -> u32 {
    v[1] - v[i as usize]
}
pub fn both(v: &Vec<u32>, i: u32) -> u32 {
    v[i as usize] * v[i as usize]
}
pub fn two(v: &Vec<u32>, i: u32, j: u32) -> u32 {
    v[j as usize] - v[i as usize]
}

#[cfg(native_oracle)]
fn main() {
    for v in [
        vec![],
        vec![0],
        vec![9, 0],
        vec![3, 7, 11],
        vec![65536, 1, u32::MAX],
        vec![u32::MAX, u32::MAX, 3],
    ] {
        for (i, j) in [
            (0u32, 1u32),
            (1, 0),
            (2, 1),
            (1, 2),
            (0, 0),
            (3, 2),
            (u32::MAX, 0),
            (0, u32::MAX),
        ] {
            let a = v.get(i as usize);
            let b = v.get(1);
            let c = v.get(j as usize);
            let pair = |p: Option<u32>, call: &dyn Fn() -> u32| {
                if let Some(n) = p {
                    assert_eq!(call(), n);
                }
                p.into_iter().collect::<Vec<_>>()
            };
            println!(
                "[{v:?},{i},{j},{:?},{:?},{:?},{:?}]",
                pair(a.zip(b).and_then(|(x, y)| x.checked_add(*y)), &|| first(
                    &v, i
                )),
                pair(b.zip(a).and_then(|(x, y)| x.checked_sub(*y)), &|| second(
                    &v, i
                )),
                pair(a.and_then(|x| x.checked_mul(*x)), &|| both(&v, i)),
                pair(c.zip(a).and_then(|(x, y)| x.checked_sub(*y)), &|| two(
                    &v, i, j
                ))
            );
        }
    }
}
