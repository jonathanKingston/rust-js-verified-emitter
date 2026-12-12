// A second application under the same explicit host contract. Use other
// layouts, initial values, names, increments and repeated target identities.
pub struct Notice {
    raw: u32,
}
pub struct Token {
    raw: u32,
}
pub struct Session {
    beats: u32,
    seen: u32,
    sum: u32,
    entries: Vec<Token>,
}
unsafe extern "Rust" {
    safe fn host_timer_function(handler: fn(&mut Session)) -> Token;
    safe fn host_event_function(handler: fn(&mut Session, Notice)) -> Token;
}
fn beat(session: &mut Session) {
    session.beats += 3;
}
fn record(session: &mut Session, notice: Notice) {
    session.sum += 9;
    session.seen = notice.raw;
}
pub fn mount() -> Session {
    let mut result = Session {
        beats: 2,
        seen: 5,
        sum: 4,
        entries: Vec::new(),
    };
    result.entries.push(host_timer_function(beat));
    result.entries.push(host_event_function(record));
    result.entries.push(host_event_function(record));
    result
}
pub fn key(token: &Token) -> u32 {
    token.raw
}
