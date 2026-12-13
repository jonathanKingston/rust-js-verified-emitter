pub struct Row {
    pub enabled: bool,
    pub position: u32,
}

pub fn front(items: &mut Vec<Row>) -> Row {
    items.remove(0)
}

pub fn second(items: &mut Vec<Row>) -> Row {
    items.remove(1)
}

#[cfg(native_oracle)]
fn main() {
    for n in [0, 1, 17, 1 << 31, u32::MAX] {
        for enabled in [false, true] {
            for (index, action) in [front, second].into_iter().enumerate() {
                let mut rows = vec![
                    Row {
                        enabled,
                        position: n,
                    },
                    Row {
                        enabled: !enabled,
                        position: 5,
                    },
                ];
                let picked = action(&mut rows);
                println!(
                    "[{index},{n},{enabled},{},{},{},{}]",
                    picked.enabled, picked.position, rows[0].enabled, rows[0].position
                );
            }
        }
    }
}
