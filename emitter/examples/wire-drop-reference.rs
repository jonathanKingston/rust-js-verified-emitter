use core_ir::{
    ExecutionError, FunctionId, Host, HostCapability, HostFailure, Trap, Type, UInt, Value,
};
use std::{env, fs};

struct Fixture {
    case: String,
    reads: usize,
}

impl Host for Fixture {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        if capability.name == "open_snapshot" {
            assert!(matches!(args, [Value::Str(key)] if key.as_ref() == "wire-demo"));
            let Type::OptionalWireRecord(record) = capability.result else {
                panic!("unexpected opening capability");
            };
            return Ok(Value::OptionalWireRecord {
                record,
                token: (self.case != "none").then_some(19),
            });
        }
        assert!(matches!(args, [Value::WireRecord { token: 19, .. }]));
        assert_eq!(capability.result, Type::UInt(UInt::U32));
        self.reads += 1;
        let version = match self.case.as_str() {
            "empty" => 12,
            "populated" => 9,
            "overflow" => u32::MAX,
            _ => panic!("unexpected wire field observation"),
        };
        Ok(Value::UInt {
            ty: UInt::U32,
            value: version.into(),
        })
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [source, manifest, bindings, case] = args.as_slice() else {
        return Err("expected SOURCE MANIFEST HOST_BINDINGS CASE".into());
    };
    let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc_wire(
        &fs::read(source)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    let mut fixture = Fixture {
        case: case.clone(),
        reads: 0,
    };
    match unit.execute_with_host(
        FunctionId(0),
        &[],
        200,
        &mut unit.record_storage(),
        &mut fixture,
    ) {
        Ok(Value::UInt {
            ty: UInt::U32,
            value,
        }) => println!("{value}"),
        Err(ExecutionError::Trap(Trap::Overflow)) => println!("overflow"),
        other => panic!("unexpected cleanup fixture result: {other:?}"),
    }
    assert_eq!(fixture.reads, usize::from(case != "none"));
    Ok(())
}
