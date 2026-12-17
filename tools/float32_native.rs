mod float32;
use float32::*;
use std::io::{self, Read, Write};
fn main() {
    let mut data = Vec::new();
    io::stdin().read_to_end(&mut data).unwrap();
    let mut out = Vec::with_capacity(data.len() * 5);
    for row in data.chunks_exact(16) {
        let a = f32::from_bits(u32::from_le_bytes(row[0..4].try_into().unwrap()));
        let b = f32::from_bits(u32::from_le_bytes(row[4..8].try_into().unwrap()));
        let n = f64::from_bits(u64::from_le_bytes(row[8..16].try_into().unwrap()));
        for v in [
            copy(a),
            add(a, b),
            sub(a, b),
            mul(a, b),
            div(a, b),
            rem(a, b),
            neg(a),
            nonexact(a, b),
            literal(a),
            narrow(n),
        ] {
            out.extend(v.to_bits().to_le_bytes());
        }
        out.extend(widen(a).to_bits().to_le_bytes());
    }
    io::stdout().write_all(&out).unwrap();
}
