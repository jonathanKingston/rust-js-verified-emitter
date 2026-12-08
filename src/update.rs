pub fn update_count(count: u32, increment: bool) -> u32 {
    if increment {
        if count < 10 {
            count + 1
        } else {
            count
        }
    } else if count > 0 {
        count - 1
    } else {
        count
    }
}

pub struct Counter {
    pub count: u32,
}

impl Counter {
    pub fn update(&mut self, increment: bool) {
        self.count = update_count(self.count, increment);
    }
}

pub fn update_mut(count: u32, increment: bool) -> u32 {
    let mut counter = Counter { count };
    counter.update(increment);
    counter.count
}
