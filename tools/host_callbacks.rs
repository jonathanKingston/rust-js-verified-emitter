// Host callbacks: named functions the checked host calls with the state.
pub struct Event {
    raw: u32,
}

pub struct Function {
    raw: u32,
}

pub struct App {
    clicks: u32,
    last: u32,
    ticks: u32,
    handles: Vec<Function>,
}

unsafe extern "Rust" {
    safe fn host_event_function(handler: fn(&mut App, Event)) -> Function;
    safe fn host_timer_function(handler: fn(&mut App)) -> Function;
}

fn on_click(app: &mut App, event: Event) {
    app.clicks += 1;
    app.last = event.raw;
}

fn on_tick(app: &mut App) {
    app.ticks += 1;
}

fn register(app: &mut App, handler: fn(&mut App, Event)) {
    let function = host_event_function(handler);
    app.handles.push(function);
}

pub fn mount() -> App {
    let mut app = App {
        clicks: 0,
        last: 0,
        ticks: 0,
        handles: Vec::new(),
    };
    register(&mut app, on_click);
    app.handles.push(host_timer_function(on_tick));
    app
}

pub fn handle(function: &Function) -> u32 {
    function.raw
}
