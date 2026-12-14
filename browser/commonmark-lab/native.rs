// Replay the host's operation tape without JS arithmetic or a Wasm ABI.
mod renderer;
use std::io::{self, Read, Write};

fn main() -> io::Result<()> {
    let mut input = io::stdin().lock();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut tag = [0];
    let mut word = [0; 4];
    while input.read(&mut tag)? != 0 {
        input.read_exact(&mut word)?;
        let index = u32::from_le_bytes(word);
        input.read_exact(&mut word)?;
        let len = u32::from_le_bytes(word);
        let mut bytes = vec![0; len as usize];
        input.read_exact(&mut bytes)?;
        let op = match tag[0] {
            0 => renderer::block(&bytes, len),
            1 => renderer::inline(&bytes, index),
            _ => panic!("unknown operation"),
        };
        for value in [op.kind, op.start, op.end, op.next, op.arg] {
            output.write_all(&value.to_le_bytes())?;
        }
    }
    output.flush()
}
