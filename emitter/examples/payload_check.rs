//! Opt-in test driver. The production and scalar CLIs do not dispatch here.
use std::{
    env, fs,
    io::{self, BufRead},
    path::Path,
};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let [input, manifest, out]: [String; 3] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: payload_check LLBC MANIFEST OUTPUT.mjs")?;
    let unit =
        llbc_emit_js::compilation::payloads::compile(&fs::read(input)?, &fs::read(manifest)?)?;
    let js = unit.emit()?;
    let types = unit.declarations()?;
    fs::write(&out, js)?;
    fs::write(Path::new(&out).with_extension("d.mts"), types)?;
    for line in io::stdin().lock().lines() {
        let (name, args): (String, Vec<serde_json::Value>) = serde_json::from_str(&line?)?;
        match unit.observe(&name, &args)? {
            Some(v) => println!("{v}"),
            None => println!("panic"),
        }
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("payload check: {e}");
        std::process::exit(1);
    }
}
