unsafe extern "Rust" {
    safe fn emit_notice(raw: u32);
    safe fn find_topic(raw: u32) -> u32;
    safe fn next_topic(raw: u32) -> u32;
    safe fn emit_text(raw: u32, text: &str);
    safe fn attach_topic(raw: u32, topic: &str, code: u32) -> u32;
    safe fn read_key(raw: u32) -> u32;
    safe fn host_pair(parent: u32, child: u32);
    safe fn host_insert(parent: u32, child: u32, marker: u32);
    safe fn set_pair(raw: u32, name: &str, value: &str);
    safe fn set_flag(raw: u32, value: bool);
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

    pub fn set_static(&self, text: &'static str) {
        emit_text(self.raw, text);
    }

    pub fn set_static_with_code(&self, code: u32, text: &'static str) -> Subscription {
        Subscription {
            raw: attach_topic(self.raw, text, code),
        }
    }

    pub fn two_text_sources(&self, text: &'static str, other: &str) {
        emit_text(self.raw, text);
        let _ = other;
    }

    pub fn forward_text_pair(&self, name: &str, value: &str) {
        set_pair(self.raw, name, value);
    }

    pub fn forward_flag(&self, value: bool) {
        set_flag(self.raw, value);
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

fn wrap_subscription(raw: u32) -> Option<Subscription> {
    if raw == 0 {
        None
    } else {
        Some(Subscription { raw })
    }
}

impl Handle {
    pub fn lookup(&self) -> Option<Subscription> {
        wrap_subscription(find_topic(self.raw))
    }

    pub fn following(&self) -> Option<Subscription> {
        wrap_subscription(next_topic(self.raw))
    }
}

impl Subscription {
    pub fn read_handle_key(&self) -> u32 {
        read_key(self.raw)
    }

    pub fn pair_handles(&self, child: &Subscription) {
        host_pair(self.raw, child.raw);
    }

    pub fn insert_handle_before(&self, child: &Subscription, marker: &Subscription) {
        host_insert(self.raw, child.raw, marker.raw);
    }

    pub fn reversed_handles(&self, child: &Subscription) {
        host_pair(child.raw, self.raw);
    }

    pub fn mixed_nominal_handles(&self, child: &Handle) {
        host_pair(self.raw, child.raw);
    }
}

pub fn exercise_handles(parent: u32, child: u32, marker: u32) -> u32 {
    let parent = Subscription { raw: parent };
    let child = Subscription { raw: child };
    let marker = Subscription { raw: marker };
    parent.pair_handles(&child);
    parent.insert_handle_before(&child, &marker);
    parent.read_handle_key()
}
