unsafe extern "Rust" {
    safe fn emit_notice(raw: u32);
    safe fn attach_topic(raw: u32, topic: &str, code: u32) -> u32;
}

pub struct Handle {
    pub tag: u32,
    pub raw: u32,
}

pub struct Subscription {
    pub raw: u32,
}

impl Handle {
    pub fn notify(&self) {
        emit_notice(self.raw);
    }

    pub fn subscribe(&self, topic: &str, code: u32) -> Subscription {
        Subscription {
            raw: attach_topic(self.raw, topic, code),
        }
    }

    pub fn escape(&self) -> &u32 {
        &self.raw
    }

    pub fn duplicate(&self) {
        emit_notice(self.raw);
        emit_notice(self.raw);
    }

    pub fn writable(&mut self) {
        emit_notice(self.raw);
    }
}
