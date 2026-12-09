// UNEXECUTED future-gap probe. Direct mutable scalar cells are not established
// legacy support and are outside the current shared contract.
fn increment(value: &mut u32) {
    *value += 1;
}

pub fn scalar_cell(value: u32) -> u32 {
    let mut cell = value;
    increment(&mut cell);
    cell
}
