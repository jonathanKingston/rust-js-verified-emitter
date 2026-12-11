pub struct Task {
    pub id: u32,
    pub title: String,
}

#[derive(Clone, Copy)]
#[repr(u32)]
pub enum Filter {
    All = 0,
    Active = 1,
}

pub struct Model {
    pub tasks: Vec<Task>,
    pub next_id: u32,
    pub filter: Filter,
}

pub struct Listener {
    raw: u32,
}

pub struct App {
    pub model: Model,
    pub editing: Option<u32>,
    pub listeners: Vec<Listener>,
}

pub fn consume(app: App) -> u32 {
    app.model.next_id
}

pub fn retain_task_drop(_task: Task) {}

#[cfg(user_listener_drop)]
impl Drop for Listener {
    fn drop(&mut self) {
        self.raw = 0;
    }
}

#[cfg(native_oracle)]
static REMOVE_CALLS: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);

#[cfg(native_oracle)]
impl Listener {
    fn remove(&self) {
        let _ = self.raw;
        REMOVE_CALLS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    }
}

#[cfg(native_oracle)]
fn main() {
    let answer = consume(App {
        model: Model {
            tasks: vec![Task {
                id: 1,
                title: "allocated task".to_owned(),
            }],
            next_id: 2,
            filter: Filter::Active,
        },
        editing: Some(1),
        listeners: vec![Listener { raw: 11 }, Listener { raw: 12 }],
    });
    assert_eq!(answer, 2);
    assert_eq!(REMOVE_CALLS.load(std::sync::atomic::Ordering::Relaxed), 0);
    Listener { raw: 13 }.remove();
    assert_eq!(REMOVE_CALLS.load(std::sync::atomic::Ordering::Relaxed), 1);
    println!("native ordered product retirement has no listener operation");
}
