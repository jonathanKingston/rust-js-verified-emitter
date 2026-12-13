pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub fn change(p: &mut Pixel, k: u32) {
    p.x = k;
}
pub fn swap(p: &mut Pixel) {
    let t = p.x;
    p.x = p.y;
    p.y = t;
}
pub fn add_one(p: &mut Pixel) -> u32 {
    p.x += 1;
    p.x
}
pub fn owned(mut p: Pixel, k: u32) -> u32 {
    p.x = k;
    p.x
}
pub fn increment(p: &mut Pixel, k: u32) -> u32 {
    p.y = k;
    p.x += k;
    p.x
}
#[cfg(native_oracle)]
fn main() {
    // Only the pinned arithmetic trap is an expected Rust result. Keep all
    // other panics fatal and visible, including inside catch_unwind.
    let ordinary = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |panic| {
        if panic.payload_as_str() != Some("attempt to add with overflow") {
            ordinary(panic);
            std::process::exit(2);
        }
    }));
    for x in [0, 1, u32::MAX - 1, u32::MAX] {
        for k in [0, 1, 2, u32::MAX] {
            let fresh = || Pixel { x, y: 9 };
            let mut p = fresh();
            change(&mut p, k);
            let set = p.x;
            swap(&mut p);
            let (left, right) = (p.x, p.y);
            let mut one = fresh();
            let mut both = fresh();
            let step = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| add_one(&mut one)));
            let inc =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| increment(&mut both, k)));
            assert_eq!(step.as_ref().ok().copied(), x.checked_add(1));
            assert_eq!(inc.as_ref().ok().copied(), x.checked_add(k));
            assert_eq!(both.y, k);
            println!(
                "[{x},{k},{set},{left},{right},{},{},{},{},{},{}]",
                owned(fresh(), k),
                step.is_err(),
                one.x,
                inc.is_err(),
                both.x,
                both.y
            );
        }
    }
}
