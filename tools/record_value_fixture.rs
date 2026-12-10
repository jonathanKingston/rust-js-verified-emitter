pub struct Counter {
    pub count: u32,
    pub enabled: bool,
}
pub struct Snapshot {
    pub before: Counter,
    pub after: Counter,
    pub alias: Counter,
    pub observed: u32,
}
pub struct Empty {}
fn advance(mut value: Counter) -> Counter {
    value.count += 1;
    value
}
pub fn snapshot(count: u32, enabled: bool) -> Snapshot {
    let before = Counter { count, enabled };
    let alias = Counter {
        count: before.count,
        enabled: before.enabled,
    };
    let argument = Counter {
        count: before.count,
        enabled: before.enabled,
    };
    let after = advance(argument);
    let observed = after.count;
    Snapshot {
        before,
        after,
        alias,
        observed,
    }
}
pub fn empty() -> Empty {
    Empty {}
}
