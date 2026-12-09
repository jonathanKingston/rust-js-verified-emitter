//! Generate the two Web IDL bindings admitted by the js-dom browser ABI.
mod bindings;
mod idl;

use std::{error::Error, fs, path::Path};

fn main() -> Result<(), Box<dyn Error>> {
    let [input, output]: [_; 2] = std::env::args_os()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: webidl-dom-bindgen DOM.idl OUTPUT_DIRECTORY")?;

    let source = fs::read_to_string(input)?;
    let source = idl::without_wildcard_exposures(&source);
    let surface = idl::resolve(&source)?;
    let bindings = bindings::Bindings::new(&surface);

    let output = Path::new(&output);
    fs::create_dir_all(output)?;
    fs::write(output.join("webidl.rs"), bindings.rust())?;
    fs::write(output.join("dom-idl-signatures.json"), bindings.contracts())?;
    fs::write(output.join("dom-idl.mjs"), bindings.javascript()?)?;
    Ok(())
}
