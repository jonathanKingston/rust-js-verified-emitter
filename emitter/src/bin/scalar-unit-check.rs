//! Diagnostic reference execution of a complete scalar compilation unit.
use core_ir::{ExecutionError, FunctionId, Type, UInt, Value};
use std::{
    env, fs,
    io::{self, BufRead},
};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let [frontend, input, manifest]: [String; 3] = env::args()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: scalar-unit-check FRONTEND INPUT MANIFEST")?;
    let unit =
        llbc_emit_js::compilation::compile(&frontend, &fs::read(input)?, &fs::read(manifest)?)?;
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut fields = line.split_whitespace();
        let id = fields
            .next()
            .ok_or("missing function ID")?
            .parse::<usize>()?;
        let function = unit.functions().get(id).ok_or("unknown function")?;
        let fields = fields.collect::<Vec<_>>();
        if fields.len() != function.ir().parameters.len() {
            return Err("argument arity".into());
        }
        let arguments = function
            .ir()
            .parameters
            .iter()
            .zip(fields)
            .map(|(ty, text)| -> Result<_, Box<dyn std::error::Error>> {
                Ok(match ty {
                    Type::UInt(UInt::U32) => Value::UInt {
                        ty: UInt::U32,
                        value: text.parse::<u32>()?.into(),
                    },
                    Type::Bool => Value::Bool(text.parse()?),
                    Type::Unit if text == "unit" => Value::Unit,
                    _ => return Err("unsupported diagnostic argument".into()),
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        match unit.execute(FunctionId(id), &arguments, 100_000) {
            Ok(Value::UInt { value, .. }) => println!("{value}"),
            Ok(Value::Bool(value)) => println!("{value}"),
            Ok(Value::Unit) => println!("unit"),
            Ok(Value::Record(_)) => {
                return Err("record results require the record diagnostic adapter".into());
            }
            Err(ExecutionError::Trap(_)) => println!("panic"),
            Err(error) => return Err(format!("reference execution: {error:?}").into()),
        }
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit check: {error}");
        std::process::exit(1)
    }
}
