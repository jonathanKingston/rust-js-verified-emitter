use core_ir::{
    ExecutionError, FunctionId, Host, HostCapability, HostFailure, Trap, Type, UInt, Value,
};
use std::{env, fs};

struct Fixture {
    source: Option<u32>,
    trace: Vec<&'static str>,
}
impl Host for Fixture {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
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

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [source, manifest, bindings, saved, delta] = args.as_slice() else {
        return Err("expected SOURCE MANIFEST HOST_BINDINGS CASE DELTA".into());
    };
    let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc_wire(
        &fs::read(source)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    let source = (saved != "none").then(|| saved.parse().unwrap());
    let mut fixture = Fixture {
        source,
        trace: Vec::new(),
    };
    let delta = Value::UInt {
        ty: UInt::U32,
        value: u64::from(delta.parse::<u32>()?),
    };
    match unit.execute_with_host(
        FunctionId(0),
        &[delta],
        300,
        &mut unit.record_storage(),
        &mut fixture,
    ) {
        Ok(Value::UInt {
            ty: UInt::U32,
            value,
        }) => println!("{value}"),
        Err(ExecutionError::Trap(Trap::Overflow)) => println!("overflow"),
        other => panic!("unexpected mixed storage result: {other:?}"),
    }
    assert_eq!(
        fixture.trace,
        if source.is_some() {
            &["open", "value"][..]
        } else {
            &["open"][..]
        }
    );
    Ok(())
}
