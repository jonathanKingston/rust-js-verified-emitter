//! Metadata-only diagnostic: does not lower or execute a Rust/host call.
use std::{env, fs};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let [source, table]: [String; 2] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: resolve-host-capabilities SOURCE.llbc AUTHORIZED-BINDINGS.json")?;
    let source: llbc_emit_js::llbc::Source = serde_json::from_slice(&fs::read(source)?)?;
    let result = llbc_emit_js::llbc_host_capabilities::resolve(&source, &fs::read(table)?)?;
    println!("{}", serde_json::to_string_pretty(&result)?);
    Ok(())
}
