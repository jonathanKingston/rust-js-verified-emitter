// Same nominal flat type for both roles: disjointness must follow allocation,
// not different nominal type IDs. No public references or host snapshot wire.
struct Cell {
    value: u32,
    begun: bool,
}
fn consume(target: &mut Cell, event: &Cell) -> u32 {
    target.begun = true;
    target.value = target.value + event.value;
    target.value
}
fn prepare(target: &mut Cell, delta: u32) -> u32 {
    let event = Cell {
        value: delta,
        begun: false,
    };
    consume(target, &event)
}
pub fn run(value: u32, delta: u32) -> u32 {
    let mut target = Cell {
        value,
        begun: false,
    };
    prepare(&mut target, delta)
}
