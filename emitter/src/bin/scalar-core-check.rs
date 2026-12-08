//! Verification driver for freshly extracted two-argument u32/bool fixtures.
use core_ir::{Type, UInt, Value};
use llbc_emit_js::{llbc, scalar_core};
use std::{
    error::Error,
    io::{self, BufRead},
};
fn run() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("usage: scalar-core-check INPUT.llbc ROOT".into());
    }
    let source: llbc::Source = serde_json::from_slice(&std::fs::read(&args[0])?)?;
    if source.charon_version != "0.1.336" || source.translated.preset != "Aeneas" {
        return Err("unexpected Charon format".into());
    }
    let roots: Vec<_> = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| {
            d.item_meta.is_local
                && !d.item_meta.is_extern
                && d.src == "Normal"
                && d.item_meta.name.last().and_then(llbc::PathPart::ident) == Some(args[1].as_str())
        })
        .collect();
    if roots.len() != 1 {
        return Err("root must resolve uniquely".into());
    }
    let function = scalar_core::lower(roots[0])?;
    if function.ir().parameters != [Type::UInt(UInt::U32), Type::Bool] {
        return Err("fixture driver expects u32/bool arguments".into());
    }
    for line in io::stdin().lock().lines() {
        let line = line?;
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() != 2 {
            return Err("expected count and bool".into());
        }
        let value = function.execute(&[
            Value::UInt {
                ty: UInt::U32,
                value: u64::from(fields[0].parse::<u32>()?),
            },
            Value::Bool(fields[1].parse()?),
        ])?;
        let Value::UInt {
            ty: UInt::U32,
            value,
        } = value
        else {
            return Err("expected u32 result".into());
        };
        println!("{value}");
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}
