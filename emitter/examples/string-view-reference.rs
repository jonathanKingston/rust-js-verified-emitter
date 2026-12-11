use core_ir::{FunctionId, Host, HostCapability, HostFailure, Operation, Type, Value};
use std::{env, fs, io::Read};

struct Fixture {
    source: Option<String>,
    trace: Vec<&'static str>,
}

impl Host for Fixture {
    fn call(&mut self, capability: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        if capability.name == "open_saved" {
            self.trace.push("open");
            assert!(matches!(args, [Value::Str(key)] if key.as_ref() == "text-view"));
            let Type::OptionalWireRecord(record) = capability.result else {
                panic!("unexpected opening capability");
            };
            return Ok(Value::OptionalWireRecord {
                record,
                token: self.source.as_ref().map(|_| 1),
            });
        }
        self.trace.push("title");
        assert!(matches!(args, [Value::WireRecord { token: 1, .. }]));
        assert_eq!(capability.result, Type::String);
        Ok(Value::String(self.source.as_ref().unwrap().as_str().into()))
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [source, manifest, bindings, mode] = args.as_slice() else {
        return Err("expected SOURCE MANIFEST HOST_BINDINGS MODE".into());
    };
    let (unit, _) = llbc_emit_js::compilation::compile_hosted_llbc_wire(
        &fs::read(source)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    let views = unit.functions()[0]
        .ir()
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter(|instruction| matches!(instruction.operation, Operation::StringAsStr(_)))
        .count();
    assert_eq!(views, 1);
    let source = match mode.as_str() {
        "absent" => None,
        "present" => {
            let mut title = String::new();
            std::io::stdin().read_to_string(&mut title)?;
            Some(title)
        }
        _ => return Err("expected present or absent".into()),
    };
    let mut fixture = Fixture {
        source,
        trace: Vec::new(),
    };
    let outcome = unit.execute_with_host(
        FunctionId(0),
        &[],
        200,
        &mut unit.record_storage(),
        &mut fixture,
    );
    let Ok(Value::String(value)) = outcome else {
        panic!("unexpected String view result");
    };
    print!("{value}");
    assert_eq!(
        fixture.trace,
        if fixture.source.is_some() {
            &["open", "title"][..]
        } else {
            &["open"][..]
        },
    );
    Ok(())
}
