unsafe extern "Rust" {
    safe fn dispose_value(value: u32);
}

pub struct Entry {
    pub selected: bool,
    pub value: u32,
}

impl Entry {
    fn dispose(self) {
        dispose_value(self.value);
    }
}

pub struct Bucket {
    pub label: u32,
    pub entries: Vec<Entry>,
    pub alternate: Vec<Entry>,
}

pub fn drain(bucket: &mut Bucket) {
    while 0 < bucket.entries.len() {
        bucket.entries.remove(0).dispose();
    }
}

#[cfg(custom_entry_drop)]
impl Drop for Entry {
    fn drop(&mut self) {
        self.selected = !self.selected;
    }
}
