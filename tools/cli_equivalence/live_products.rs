// These by-value and shared-borrow argument reads exercise the JavaScript boundary.
// No cloning, serialization, helper or callback runs in the Rust source.
pub struct Pixel {
    pub x: u32,
    pub y: u32,
}

pub struct Bounds {
    pub a: Pixel,
    pub b: Pixel,
}

pub fn first(v: Pixel) -> u32 {
    v.x
}

pub fn borrowed(v: &Pixel) -> u32 {
    v.x
}

pub fn sum(v: Pixel) -> u32 {
    v.x + v.y
}

pub fn choose(v: Pixel, horizontal: bool) -> u32 {
    if horizontal { v.x } else { v.y }
}

pub fn nested(v: Bounds) -> u32 {
    v.a.x + v.b.x
}

pub fn fresh(v: Pixel) -> Pixel {
    Pixel { x: v.y, y: v.x }
}

pub fn across(a: Pixel, b: Pixel) -> u32 {
    a.x + b.y
}

pub fn transfer(v: Pixel) -> Pixel {
    v
}

pub fn pass_group(v: Bounds) -> Bounds {
    v
}

pub fn offset(v: &Pixel, k: u32) -> u32 {
    v.x + k
}

pub fn axis(v: &Pixel, horizontal: bool) -> u32 {
    if horizontal { v.x } else { v.y }
}

#[cfg(native_oracle)]
fn main() {
    fn pixel(x: u32, y: u32) -> Pixel {
        Pixel { x, y }
    }
    for x in [0, 1, 17, 2_147_483_648, u32::MAX] {
        for y in [0, 1, 9, u32::MAX] {
            let moved = transfer(pixel(x, y));
            assert_eq!((moved.x, moved.y), (x, y));
            let group = pass_group(Bounds {
                a: moved,
                b: pixel(y, x),
            });
            assert_eq!((group.a.x, group.a.y, group.b.x, group.b.y), (x, y, y, x));
            let out = fresh(pixel(x, y));
            assert_eq!(borrowed(&pixel(x, y)), first(pixel(x, y)));
            assert_eq!(axis(&pixel(x, y), true), x);
            assert_eq!(axis(&pixel(x, y), false), y);
            let add = if x.checked_add(y).is_some() {
                assert_eq!(offset(&pixel(x, 0), y), x + y);
                let total = sum(pixel(x, y));
                assert_eq!(across(pixel(x, 0), pixel(0, y)), total);
                assert_eq!(
                    nested(Bounds {
                        a: pixel(x, 0),
                        b: pixel(y, 0)
                    }),
                    total
                );
                total.to_string()
            } else {
                String::from("null")
            };
            println!(
                "[{x},{y},{},{},{},{},{},{add}]",
                first(pixel(x, y)),
                choose(pixel(x, y), true),
                choose(pixel(x, y), false),
                out.x,
                out.y
            );
        }
    }
}
