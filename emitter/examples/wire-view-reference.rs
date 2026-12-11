use core_ir::{FunctionId, Host, HostCapability, HostFailure, RecordId, Type, UInt, Value};
use std::{env, fs};

struct Fixture {
    case: String,
    reads: usize,
}

impl Host for Fixture {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        if capability.name == "open_saved" {
            assert!(matches!(args, [Value::Str(key)] if key.as_ref() == "wire-demo"));
            let Type::OptionalWireRecord(record) = capability.result else {
                panic!("unexpected opening capability");
            };
            return Ok(Value::OptionalWireRecord {
                record,
                token: (self.case != "none").then_some(19),
            });
        }
        assert!(matches!(
            args,
            [Value::WireRecord {
                record: RecordId(0),
                token: 19
            }]
        ));
        self.reads += 1;
        Ok(match capability.result {
            Type::Bool if self.reads == 1 => Value::Bool(self.case == "enabled"),
            Type::UInt(UInt::U32) if self.case == "enabled" && self.reads == 2 => Value::UInt {
                ty: UInt::U32,
                value: u64::from(u32::MAX),
            },
            _ => panic!("unexpected wire field observation"),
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
    let value = unit.execute_with_host(
        FunctionId(0),
        &[],
        200,
        &mut unit.record_storage(),
        &mut fixture,
    )?;
    let Value::UInt {
        ty: UInt::U32,
        value,
    } = value
    else {
        return Err("unexpected wire fixture result".into());
    };
    println!("{value}");
    Ok(())
}
