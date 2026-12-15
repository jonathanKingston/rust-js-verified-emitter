pub struct Task {
    pub id: u32,
}

pub fn words(x: u32) -> Vec<u32> {
    let mut v = Vec::new();
    v.push(x);
    v
}

pub fn rows(x: u32) -> Vec<Task> {
    let mut v = Vec::new();
    v.push(Task { id: x });
    v
}

pub fn ordered(first: u32, second: u32) -> Vec<u32> {
    let mut v = Vec::new();
    v.push(second);
    v.push(first);
    v.push(second);
    v
}

pub struct Pair {
    pub left: u32,
    pub right: u32,
}

pub fn pairs(a: u32, b: u32) -> Vec<Pair> {
    let mut v = Vec::new();
    v.push(Pair { left: a, right: b });
    v.push(Pair { left: b, right: a });
    v
}

pub fn one_flag(a: bool) -> Vec<bool> {
    let mut v = Vec::new();
    v.push(a);
    v
}

pub fn flags(a: bool, b: bool) -> Vec<bool> {
    let mut v = Vec::new();
    v.push(b);
    v.push(a);
    v.push(b);
    v
}

#[cfg(custom_drop)]
impl Drop for Task {
    fn drop(&mut self) {
        self.id = 0;
    }
}

#[cfg(native_oracle)]
fn main() {
    for a in [false, true] {
        for b in [false, true] {
            println!("[{a},{b},{:?},{:?}]", one_flag(a), flags(a, b));
        }
    }
    let values = [0, 1, 0x7fff_ffff, 0x8000_0000, u32::MAX];
    for a in values {
        for b in values {
            let ids: Vec<_> = rows(a).into_iter().map(|v| v.id).collect();
            let fields: Vec<_> = pairs(a, b).into_iter().map(|v| [v.left, v.right]).collect();
            println!(
                "[{a},{b},{:?},{ids:?},{:?},{fields:?}]",
                words(a),
                ordered(a, b)
            );
        }
    }
}
