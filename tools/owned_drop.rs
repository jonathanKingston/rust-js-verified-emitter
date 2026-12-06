struct Guard {
    active: bool,
}

impl Drop for Guard {
    fn drop(&mut self) {
        if self.active {
            panic!("observable destructor");
        }
    }
}

pub fn release(active: bool) {
    let _guard = Guard { active };
}
