// Refused: const generics are outside the subset.
fn first<const N: usize>(values: [u32; N]) -> u32 {
    values[0]
}

pub fn head(value: u32) -> u32 {
    first([value, 2])
}
