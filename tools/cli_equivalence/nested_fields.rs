pub struct Point {
    pub x: u32,
}
pub struct View {
    pub at: Point,
}
pub struct Window {
    pub rank: u32,
    pub content: View,
}

pub fn write(v: &mut View, x: u32) {
    v.at.x = x;
}
pub fn deep(w: &mut Window, x: u32) {
    w.content.at.x = x;
}

#[cfg(native_oracle)]
fn main() {
    for x in [0, 1, 2, 7, 123, 2147483647, 2147483648, u32::MAX] {
        for y in [0, 1, 2, 7, 123, 2147483647, 2147483648, u32::MAX] {
            let mut a = View { at: Point { x } };
            let mut b = Window {
                rank: 3,
                content: View { at: Point { x } },
            };
            write(&mut a, y);
            deep(&mut b, y);
            println!("[{x},{y},{},{},{}]", a.at.x, b.content.at.x, b.rank);
        }
    }
}
