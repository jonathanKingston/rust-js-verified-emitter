//! Reference oracle for the source fixture. Real browser behavior is exercised
//! separately by importing the existing generated checked module.
use core_ir::{Host, HostCapability, HostFailure, Value};
use std::{env, fs};

struct TextEquality;

impl Host for TextEquality {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        if let [Value::Str(left), Value::Str(right)] = arguments
            && capability.name == "dom_text_eq"
        {
            return Ok(Value::Bool(left == right));
        }
        Err(HostFailure {
            message: "unexpected fixture host call".into(),
        })
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [input, manifest, bindings] = args.as_slice() else {
        return Err("expected INPUT MANIFEST BINDINGS".into());
    };
    let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc(
        &fs::read(input)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    let mut storage = unit.record_storage();
    let mut host = TextEquality;
    for export in unit.exports() {
        let Value::Bool(value) =
            unit.execute_with_host_and_storage(export.function, &[], 100, &mut storage, &mut host)?
        else {
            return Err("expected boolean fixture result".into());
        };
        println!("{value}");
    }
    Ok(())
}
