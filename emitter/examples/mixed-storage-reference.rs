use core_ir::{
    ExecutionError, FunctionId, Host, HostCapability, HostFailure, Operation, Trap, Type, UInt,
    Value,
};
use std::{env, fs};

struct Fixture {
    source: Option<u32>,
    trace: Vec<&'static str>,
}
impl Host for Fixture {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        if capability.name == "text_word" {
            self.trace.push("text");
            assert!(matches!(args, [Value::Str(text)] if text.as_ref() == "suffix-text"));
            assert_eq!(capability.result, Type::UInt(UInt::U32));
            return Ok(Value::UInt {
                ty: UInt::U32,
                value: 0,
            });
        }
        if capability.name == "read_host" {
            self.trace.push("leaf");
            assert!(matches!(args, [Value::UInt { ty: UInt::U32, value: raw },
                Value::Str(text), Value::UInt { ty: UInt::U32, value: argument }]
                if Some(*raw as u32) == self.source.or(Some(23))
                    && text.as_ref() == "leaf-text" && argument >= raw));
            assert_eq!(capability.result, Type::UInt(UInt::U32));
            return Ok(args[2].clone());
        }
        if capability.name == "open_saved" {
            self.trace.push("open");
            assert!(matches!(args, [Value::Str(key)] if key.as_ref() == "wire-and-storage"));
            let Type::OptionalWireRecord(record) = capability.result else {
                panic!("unexpected opening capability");
            };
            return Ok(Value::OptionalWireRecord {
                record,
                token: self.source.map(|_| 19),
            });
        }
        self.trace.push("value");
        assert!(matches!(args, [Value::WireRecord { token: 19, .. }]));
        assert_eq!(capability.result, Type::UInt(UInt::U32));
        Ok(Value::UInt {
            ty: UInt::U32,
            value: self.source.unwrap().into(),
        })
    }
}

fn owned_json(unit: &core_ir::CompilationUnit, value: &Value) -> serde_json::Value {
    match value {
        Value::UInt {
            ty: UInt::U32,
            value,
        } => (*value).into(),
        Value::Vector { elements, .. } => elements
            .iter()
            .map(|value| owned_json(unit, value))
            .collect(),
        Value::Record(record) => unit.records()[record.record_id().0]
            .fields
            .iter()
            .zip(record.fields())
            .map(|(field, value)| (field.name.clone(), owned_json(unit, value)))
            .collect(),
        _ => panic!("unexpected mixed owned value: {value:?}"),
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [source, manifest, bindings, saved, delta, root] = args.as_slice() else {
        return Err("expected SOURCE MANIFEST HOST_BINDINGS CASE DELTA ROOT".into());
    };
    let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc_wire(
        &fs::read(source)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    if matches!(root.as_str(), "observe_vec_append" | "observe_snapshot_vec") {
        let mut found = false;
        for block in &unit.functions()[0].ir().blocks {
            for (index, append) in block.instructions.iter().enumerate() {
                let Operation::VectorAppend { vector, value } = append.operation else {
                    continue;
                };
                let read = &block.instructions[index - 1];
                let write = &block.instructions[index + 1];
                let Operation::RecordRead { record, field } = read.operation else {
                    panic!("projected append must read the private field at activation");
                };
                assert_eq!(vector, read.result);
                assert!(matches!(write.operation,
                    Operation::RecordWrite { record: target, field: slot, value: stored }
                        if target == record && slot == field && stored == append.result));
                assert!(
                    block.instructions[..index - 1]
                        .iter()
                        .any(|instruction| instruction.result == value
                            && matches!(instruction.operation, Operation::Call { .. }))
                );
                found = true;
            }
        }
        assert!(found, "expected a projected append in the lowered Core");
    }
    let source = (saved != "none").then(|| saved.parse().unwrap());
    let mut fixture = Fixture {
        source,
        trace: Vec::new(),
    };
    let delta = Value::UInt {
        ty: UInt::U32,
        value: u64::from(delta.parse::<u32>()?),
    };
    let result = unit.execute_with_host(
        FunctionId(0),
        &[delta],
        300,
        &mut unit.record_storage(),
        &mut fixture,
    );
    let mut expected_trace = vec!["open"];
    if source.is_some() {
        expected_trace.push("value");
    }
    if matches!(
        root.as_str(),
        "observe_text_helper" | "observe_vec_append" | "observe_snapshot_vec"
    ) && result.is_ok()
    {
        expected_trace.push("text");
    }
    if matches!(
        root.as_str(),
        "observe_readonly_host" | "observe_static_host"
    ) && result.is_ok()
    {
        expected_trace.push("leaf");
    }
    assert_eq!(fixture.trace, expected_trace);
    match result {
        Ok(Value::UInt {
            ty: UInt::U32,
            value,
        }) => println!("{value}"),
        Ok(value @ Value::Record(_)) => println!("{}", owned_json(&unit, &value)),
        Err(ExecutionError::Trap(Trap::Overflow)) => println!("overflow"),
        other => panic!("unexpected mixed storage result: {other:?}"),
    }
    Ok(())
}
