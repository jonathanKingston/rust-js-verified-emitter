#[path = "typed_host_imports/checked_result.rs"]
mod checked_result;

use backend_js::{HostImport, LoweringError, lower_unit_with_host_imports};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const COUNT: Type = Type::UInt(UInt::U32);

fn step(result: usize, capability: usize, input: usize) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation: Operation::HostCall {
            capability: HostCapabilityId(capability),
            arguments: vec![ValueId(input)],
        },
    }
}

fn build(
    function: Function,
    capabilities: Vec<HostCapability>,
    records: Vec<RecordLayout>,
) -> CompilationUnit {
    CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        records,
        vec![],
        capabilities,
    )
    .unwrap()
}

fn program() -> CompilationUnit {
    build(
        Function {
            parameters: vec![COUNT],
            result: COUNT,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), COUNT)],
                instructions: vec![step(1, 0, 0), step(2, 1, 1)],
                terminator: Terminator::Return(ValueId(2)),
            }],
        },
        ["record", "finish", "unused"]
            .into_iter()
            .map(|name| HostCapability {
                name: name.into(),
                parameters: vec![COUNT],
                result: COUNT,
            })
            .collect(),
        vec![],
    )
}

fn data_module(source: &str) -> String {
    use std::fmt::Write as _;
    let mut url = String::from("data:text/javascript,");
    for byte in source.bytes() {
        write!(&mut url, "%{byte:02X}").unwrap();
    }
    url
}

fn binding<'a>(capability: usize, specifier: &'a str, exported_name: &'a str) -> HostImport<'a> {
    HostImport {
        capability: HostCapabilityId(capability),
        specifier,
        exported_name,
    }
}

#[test]
fn approved_primitive_imports_run_once_in_order_and_propagate_host_exceptions() {
    let specifier = data_module(
        "export function record(x) {events.push(['record', x]); if(x===9)throw failure; return (x+1)>>>0;}
         export function finish(x) {events.push(['finish', x]); return (x+1)>>>0;}",
    );
    let unit = program();
    let generated = lower_unit_with_host_imports(
        &unit,
        &[
            binding(1, &specifier, "finish"),
            binding(0, &specifier, "record"),
            // An unused authorization does not load its module.
            binding(2, "./absent-module.mjs", "unused"),
        ],
    )
    .unwrap();
    assert!(!generated.source().contains("absent-module"));
    assert_eq!(generated.source().matches("import ").count(), 2);
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
globalThis.events = [];
globalThis.failure = new Error('specific host failure');
const {run} = await import('data:text/javascript,' + encodeURIComponent(src));
assert.equal(run(5), 7);
assert.deepEqual(events, [['record',5],['finish',6]]);
assert.throws(() => run(9), error => error === failure);
assert.deepEqual(events, [['record',5],['finish',6],['record',9]]);
assert.throws(() => run('5'), {name:'RangeError', message:'Expected a Rust u32'});
assert.equal(events.length, 3);
"#;
    let mut node = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let output = node.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn missing_duplicate_and_unknown_imports_fail_before_emission() {
    let unit = program();
    let cases = [
        (
            vec![binding(0, "./checked.mjs", "record")],
            LoweringError::UnsupportedOperation(ValueId(2)),
        ),
        (
            vec![
                binding(0, "./checked.mjs", "record"),
                binding(0, "./checked.mjs", "finish"),
            ],
            LoweringError::InvalidHostImport(HostCapabilityId(0)),
        ),
        (
            vec![binding(5, "./checked.mjs", "record")],
            LoweringError::InvalidHostImport(HostCapabilityId(5)),
        ),
    ];
    for (imports, expected) in cases {
        assert_eq!(
            lower_unit_with_host_imports(&unit, &imports).unwrap_err(),
            expected
        );
    }
}

#[test]
fn target_refuses_a_structural_host_result_even_when_unused() {
    let function = Function {
        parameters: vec![COUNT],
        result: COUNT,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), COUNT)],
            instructions: vec![step(1, 0, 0)],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let unit = build(
        function,
        vec![HostCapability {
            name: "snapshot".into(),
            parameters: vec![COUNT],
            result: Type::OptionalRecord(RecordId(0)),
        }],
        vec![RecordLayout { fields: vec![] }],
    );
    assert_eq!(
        lower_unit_with_host_imports(&unit, &[binding(0, "./checked.mjs", "snapshot")])
            .unwrap_err(),
        LoweringError::UnsupportedHostSignature(HostCapabilityId(0)),
    );
}
