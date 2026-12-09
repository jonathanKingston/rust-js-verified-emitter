//! Test-only private Core storage observation. Not an emitted/public reference ABI.
use core_ir::{ExecutionError, FunctionId, RecordAccess, Type, UInt, Value};
use std::{
    env, fs,
    io::{self, BufRead},
};
fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    if args.len() != 2 {
        return Err("usage: llbc-storage-state SOURCE MANIFEST".into());
    }
    let unit =
        llbc_emit_js::compilation::compile("llbc", &fs::read(&args[0])?, &fs::read(&args[1])?)?;
    // The single-root fixture has exactly one direct private dependency.
    if unit.functions().len() != 2 {
        return Err("private-state fixture requires exactly two functions".into());
    }
    let [
        Type::RecordRef {
            record,
            access: RecordAccess::ReadWrite,
        },
        Type::UInt(UInt::U32),
    ] = unit.functions()[1].ir().parameters.as_slice()
    else {
        return Err("unexpected private-state fixture signature".into());
    };
    if unit.records()[record.0]
        .fields
        .iter()
        .map(|f| f.name.as_str())
        .collect::<Vec<_>>()
        != ["first", "second", "enabled"]
    {
        return Err("unexpected private-state fixture layout".into());
    }
    for line in io::stdin().lock().lines() {
        let line = line?;
        let f: Vec<_> = line.split_whitespace().collect();
        if f.len() != 4 {
            return Err("expected first second enabled amount".into());
        }
        let first = f[0].parse::<u32>()?;
        let second = f[1].parse::<u32>()?;
        let enabled = f[2].parse::<bool>()?;
        let amount = f[3].parse::<u32>()?;
        let mut storage = unit.record_storage();
        let handle = storage.allocate(
            *record,
            vec![word(first), word(second), Value::Bool(enabled)],
            RecordAccess::ReadWrite,
        )?;
        let outcome = match unit.execute_in_storage(
            FunctionId(1),
            &[Value::RecordRef(handle.clone()), word(amount)],
            1000,
            &mut storage,
        ) {
            Ok(Value::Unit) => "ok",
            Err(ExecutionError::Trap(_)) => "panic",
            other => return Err(format!("unexpected private execution: {other:?}").into()),
        };
        let Value::Record(snapshot) = storage.snapshot(&handle)? else {
            return Err("expected record snapshot".into());
        };
        let [
            Value::UInt { value: first, .. },
            Value::UInt { value: second, .. },
            Value::Bool(enabled),
        ] = snapshot.fields()
        else {
            return Err("unexpected snapshot".into());
        };
        println!(
            "{{\"outcome\":\"{outcome}\",\"first\":{first},\"second\":{second},\"enabled\":{enabled}}}"
        );
    }
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("private storage diagnostic: {error}");
        std::process::exit(1);
    }
}
