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
    let exports = unit.exports();
    let [export] = exports else {
        return Err("expected one text fixture export".into());
    };
    let expected = match export.name.as_str() {
        "restore_title" => (1, 0, 0),
        "trim_saved_title" => (1, 1, 0),
        "saved_title_is_blank" | "select_saved_title" => (1, 1, 1),
        _ => return Err("unknown text fixture".into()),
    };
    let methods = unit
        .functions()
        .iter()
        .flat_map(|function| &function.ir().blocks)
        .flat_map(|block| &block.instructions)
        .fold(
            (0, 0, 0),
            |(views, trims, empty), instruction| match instruction.operation {
                Operation::StringAsStr(_) => (views + 1, trims, empty),
                Operation::StrTrim(_) => (views, trims + 1, empty),
                Operation::StrIsEmpty(_) => (views, trims, empty + 1),
                _ => (views, trims, empty),
            },
        );
    assert_eq!(methods, expected);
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
    match outcome {
        Ok(Value::String(value)) => print!("{value}"),
        Ok(Value::Bool(value)) => print!("{value}"),
        _ => panic!("unexpected String view result"),
    }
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
