// A closure literal is refused, even one that captures nothing: host callbacks are named fns.
pub struct Event {
    raw: u32,
}
pub struct Function {
    raw: u32,
}
pub struct App {
    last: u32,
}
unsafe extern "Rust" {
    safe fn host_event_function(handler: fn(&mut App, Event)) -> Function;
}
pub fn mount() -> App {
    let f = host_event_function(|app, event| app.last = event.raw);
    App { last: f.raw }
}
