// Link the original Rust file to a host implementing the same Rust ABI.
// The dispatch wrappers live inside the module to inspect private state.
mod app {
    include!("../../host_callbacks.rs");
    use std::sync::Mutex;

    type EventFn = fn(&mut App, Event);
    type TimerFn = fn(&mut App);
    static EVENT: Mutex<Option<EventFn>> = Mutex::new(None);
    static TIMER: Mutex<Option<TimerFn>> = Mutex::new(None);

    #[unsafe(export_name = "host_event_function")]
    fn event(h: EventFn) -> Function {
        *EVENT.lock().unwrap() = Some(h);
        Function { raw: 1 }
    }
    #[unsafe(export_name = "host_timer_function")]
    fn timer(h: TimerFn) -> Function {
        *TIMER.lock().unwrap() = Some(h);
        Function { raw: 2 }
    }
    pub fn trace() {
        let mut first = mount();
        let click = EVENT.lock().unwrap().unwrap();
        let tick = TIMER.lock().unwrap().unwrap();
        let mut second = mount();
        assert_eq!(
            first.handles.iter().map(handle).collect::<Vec<_>>(),
            vec![1, 2]
        );
        for (i, raw) in (0..64u32).map(|x| x.wrapping_mul(0x9e3779b9)).enumerate() {
            let current = if i % 3 == 0 { &mut first } else { &mut second };
            if i % 4 == 0 {
                tick(current)
            } else {
                click(current, Event { raw })
            }
            println!(
                "{} {} {} {} {} {}",
                first.clicks, first.last, first.ticks, second.clicks, second.last, second.ticks
            );
        }
        first.clicks = u32::MAX;
        let before = first.last;
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| click(
                &mut first,
                Event { raw: 9 }
            )))
            .is_err()
        );
        assert_eq!((first.clicks, first.last), (u32::MAX, before));
    }
}
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    app::trace();
}
