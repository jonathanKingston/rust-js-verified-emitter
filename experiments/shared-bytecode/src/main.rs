//! Experimental byte-slice backend. Only accepts trusted local Charon output.
mod streams;
use llbc_emit_js::llbc;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [path, out, names @ ..] = args.as_slice() else {
        return Err("usage: shared-bytecode INPUT.llbc OUTPUT_PREFIX ROOT...".into());
    };
    let source: llbc::Source = serde_json::from_slice(&std::fs::read(path)?)?;
    if source.has_errors
        || source.charon_version != "0.1.336"
        || source.translated.preset != "Aeneas"
    {
        return Err("unexpected Charon format".into());
    }
    streams::compile(&source, out, names)
}
fn uint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}
