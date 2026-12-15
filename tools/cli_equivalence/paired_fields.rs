pub struct Cell {
    pub n: u32,
}

pub struct Row {
    pub key: u32,
    pub value: u32,
}

pub fn copy(a: &mut Cell, b: &mut Cell) {
    a.n = b.n;
    b.n = 0;
}

pub fn take(a: &mut Row, b: &mut Row) {
    a.key = b.value;
    b.value = 17;
}

#[cfg(native_oracle)]
fn main() {
    let values = [0_u32, 1, 2, 17, 23, 99, i32::MAX as u32, u32::MAX];
    for x in values {
        for y in values {
            let mut a = Cell { n: x };
            let mut b = Cell { n: y };
            copy(&mut a, &mut b);
            let mut c = Row { key: x, value: 3 };
            let mut d = Row { key: 4, value: y };
            take(&mut c, &mut d);
            println!(
                "[{x},{y},{},{},{},{},{},{}]",
                a.n, b.n, c.key, c.value, d.key, d.value
            );
        }
    }
}
