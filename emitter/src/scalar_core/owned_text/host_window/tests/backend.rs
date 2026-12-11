//! Backend control built directly from Core to compare the fixture's effects.
//! Source admission is checked separately; this does not compile the Rust fixture.
use backend_js::{HostImport, lower_unit_with_host_imports};
use core_ir::{
    Block, BlockId, Boundary, CompilationUnit, Edge, ExecutionError, Export, Function, FunctionId,
    Host, HostCapability, HostCapabilityId, HostFailure, Instruction, Operation, PointerWidth,
    Terminator, Type, UInt, Value, ValueId,
};
use std::{
    fs,
    io::Write,
    path::Path,
    process::{Command, Stdio},
};

const ACTIVE: &str = "#/active";
const COMPLETED: &str = "#/completed";
const CASES: [(&str, &str, &str, &str); 7] = [
    (ACTIVE, "none", "1", "read,#/active"),
    (COMPLETED, "none", "2", "read,#/active,#/completed"),
    ("quoted \"é😀", "none", "0", "read,#/active,#/completed"),
    (ACTIVE, COMPLETED, "1", "read,#/active"),
    ("other", "read", "failure", "read"),
    ("other", ACTIVE, "failure", "read,#/active"),
    ("other", COMPLETED, "failure", "read,#/active,#/completed"),
];

fn number(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

fn graph(profile: PointerWidth) -> CompilationUnit {
    let instruction = |result, operation| Instruction {
        result: ValueId(result),
        operation,
    };
    let host = |capability, arguments: Vec<usize>| Operation::HostCall {
        capability: HostCapabilityId(capability),
        arguments: arguments.into_iter().map(ValueId).collect(),
    };
    let branch = |test, yes, no, args| Terminator::Branch {
        condition: ValueId(test),
        yes: Edge {
            target: BlockId(yes),
            arguments: vec![],
        },
        no: Edge {
            target: BlockId(no),
            arguments: args,
        },
    };
    let returning = |id, number_value| Block {
        parameters: vec![],
        instructions: vec![instruction(id, Operation::Literal(number(number_value)))],
        terminator: Terminator::Return(ValueId(id)),
    };
    let function = Function {
        parameters: vec![],
        result: Type::UInt(UInt::U32),
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![
                    instruction(0, host(0, vec![])),
                    instruction(1, Operation::StringAsStr(ValueId(0))),
                    instruction(2, Operation::Literal(Value::Str(ACTIVE.into()))),
                    instruction(3, host(1, vec![1, 2])),
                ],
                terminator: branch(3, 1, 2, vec![ValueId(1)]),
            },
            returning(4, 1),
            Block {
                parameters: vec![(ValueId(5), Type::Str)],
                instructions: vec![
                    instruction(6, Operation::Literal(Value::Str(COMPLETED.into()))),
                    instruction(7, host(1, vec![5, 6])),
                ],
                terminator: branch(7, 3, 4, vec![]),
            },
            returning(8, 2),
            returning(9, 0),
        ],
    };
    CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "select_route".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![],
        vec![],
        vec![
            HostCapability {
                name: "read".into(),
                parameters: vec![],
                result: Type::String,
            },
            HostCapability {
                name: "compare".into(),
                parameters: vec![Type::Str, Type::Str],
                result: Type::Bool,
            },
        ],
    )
    .unwrap()
}
struct Oracle<'a> {
    text: &'a str,
    fail_at: &'a str,
    calls: Vec<String>,
}
impl Host for Oracle<'_> {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        if let ("open_saved", [Value::Str(label)]) = (capability.name.as_str(), arguments) {
            assert_eq!(label.as_ref(), "route-start");
            let Type::OptionalWireRecord(record) = capability.result else {
                panic!("incorrect saved-state capability");
            };
            return Ok(Value::OptionalWireRecord {
                record,
                token: None,
            });
        }
        let (event, result) = match (capability.name.as_str(), arguments) {
            ("read" | "get_owned_text", []) => ("read", Value::String(self.text.into())),
            ("compare" | "equal_text", [Value::Str(left), Value::Str(right)]) => {
                assert_eq!(left.as_ref(), self.text);
                (right.as_ref(), Value::Bool(left == right))
            }
            _ => panic!("unexpected host operation"),
        };
        self.calls.push(event.into());
        if event == self.fail_at {
            Err(HostFailure {
                message: "original failure".into(),
            })
        } else {
            Ok(result)
        }
    }
}

fn verify_core(unit: &CompilationUnit) {
    let host_capability = |fail_at| {
        let index = unit
            .host_capabilities()
            .iter()
            .position(|capability| {
                if fail_at == "read" {
                    matches!(capability.name.as_str(), "read" | "get_owned_text")
                } else {
                    matches!(capability.name.as_str(), "compare" | "equal_text")
                }
            })
            .expect("selected text host capability");
        HostCapabilityId(index)
    };
    for (text, fail_at, expected, calls) in CASES {
        let mut oracle = Oracle {
            text,
            fail_at,
            calls: vec![],
        };
        let outcome = unit.execute_with_host(
            FunctionId(0),
            &[],
            200,
            &mut unit.record_storage(),
            &mut oracle,
        );
        assert_eq!(oracle.calls.join(","), calls);
        if expected == "failure" {
            assert_eq!(
                outcome,
                Err(ExecutionError::HostFailure {
                    capability: host_capability(fail_at),
                    error: HostFailure {
                        message: "original failure".into()
                    }
                })
            );
        } else {
            let expected: u32 = expected.parse().unwrap();
            if matches!(unit.functions()[0].ir().result, Type::Record(_)) {
                let Value::Record(result) = outcome.unwrap() else {
                    panic!("missing route record");
                };
                let [stamp, Value::Enum { discriminant, .. }] = result.fields() else {
                    panic!("incorrect route state fields");
                };
                assert_eq!(*stamp, number(10));
                assert_eq!(*discriminant, expected);
            } else {
                assert_eq!(outcome, Ok(number(u64::from(expected))));
            }
        }
    }
}

#[test]
#[ignore = "requires the native Rust text fixture"]
fn ordered_owned_host_text_core_and_oxc() {
    let native = std::env::var_os("LLBC_ROUTE_TEXT_NATIVE").unwrap();
    for (text, fail_at, expected, calls) in CASES {
        let outcome = Command::new(Path::new(&native))
            .args([text, fail_at])
            .output()
            .unwrap();
        assert!(outcome.status.success(), "native failure: {:?}", outcome);
        assert!(outcome.stderr.is_empty());
        assert_eq!(
            String::from_utf8(outcome.stdout).unwrap(),
            format!("{expected}\n{calls}\n")
        );
    }
    let cases = serde_json::to_string(&CASES).unwrap();
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = graph(profile);
        verify_core(&unit);
        let js=lower_unit_with_host_imports(&unit,&[
            HostImport{
                capability:HostCapabilityId(0),
                specifier:"data:text/javascript,export const read=()=>globalThis.routeFixture.read()",
                exported_name:"read",
            },
            HostImport{
                capability:HostCapabilityId(1),
                specifier:"data:text/javascript,export const compare=(a,b)=>globalThis.routeFixture.compare(a,b)",
                exported_name:"compare",
            },
        ]).unwrap();
        let script = r#"
            import assert from 'node:assert/strict';
            let source='';
            for await (const part of process.stdin) source+=part;
            const {select_route}=await import('data:text/javascript,'+encodeURIComponent(source));
            for(const [text,failAt,expected,trace] of JSON.parse(process.argv[1])) {
                const error=new Error('original failure');
                const events=[];
                globalThis.routeFixture={
                    read() {events.push('read'); if(failAt==='read')throw error; return text;},
                    compare(left,right) {assert.equal(left,text); events.push(right); if(failAt===right)throw error; return left===right;}
                };
                if(expected==='failure') assert.throws(select_route, actual=>actual===error);
                else assert.equal(select_route(),Number(expected));
                assert.equal(events.join(','),trace);
            }
            console.log('checked route effects');
        "#;
        let mut child = Command::new("node")
            .args(["--input-type=module", "-e", script, &cases])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(js.source().as_bytes())
            .unwrap();
        let outcome = child.wait_with_output().unwrap();
        assert!(
            outcome.status.success(),
            "{}",
            String::from_utf8_lossy(&outcome.stderr)
        );
        assert!(outcome.stderr.is_empty());
        assert_eq!(outcome.stdout, b"checked route effects\n");
    }
}

#[test]
#[ignore = "requires pinned Charon source for the hosted route fixture"]
fn extracted_route_emits_a_validated_host_graph() {
    use llbc_emit_js::compilation::{compile_hosted_llbc, compile_hosted_llbc_wire};

    let manifest = br#"{
        "roots":["select_route"],
        "exports":[{"name":"select_route","function":0}],
        "boundary":"checked_rust_scalars"
    }"#;
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_ROUTE_TEXT_FIXTURES").unwrap());
    for (name, profile) in [
        ("host", PointerWidth::Bits64),
        ("wasm32", PointerWidth::Bits32),
    ] {
        let input = fs::read(stage.join(format!("{name}.llbc"))).unwrap();
        let (unit, targets) =
            compile_hosted_llbc_wire(&input, manifest, super::FIXTURE_BINDINGS).unwrap();
        assert_eq!(unit.profile(), profile);
        assert!(targets.wire_imports.is_empty());
        assert!(targets.wire_fields.is_empty());
        let mut imports = targets
            .imports
            .iter()
            .map(|target| (target.specifier.as_str(), target.exported_name.as_str()))
            .collect::<Vec<_>>();
        imports.sort_unstable();
        assert_eq!(
            imports,
            [
                ("./fixture-host.mjs", "equal_text"),
                ("./fixture-host.mjs", "get_owned_text"),
            ]
        );
        let [body] = unit.functions() else {
            panic!("only certified host leaves were inlined")
        };
        let instructions = body
            .ir()
            .blocks
            .iter()
            .flat_map(|block| &block.instructions);
        assert_eq!(
            instructions
                .clone()
                .filter(|row| matches!(row.operation, Operation::StringAsStr(_)))
                .count(),
            1
        );
        assert_eq!(
            instructions
                .filter(|row| matches!(row.operation, Operation::HostCall { .. }))
                .count(),
            3
        );
        verify_core(&unit);
        assert_eq!(
            compile_hosted_llbc(&input, manifest, super::FIXTURE_BINDINGS)
                .err()
                .as_deref(),
            Some("scalar Core refuses call unwind effects")
        );
    }
}

#[test]
#[ignore = "requires pinned Charon source for both private route profiles"]
fn extracted_hosted_route_preserves_mutable_suffix() {
    let manifest = br#"{
        "roots":["run_route"],
        "exports":[{"name":"run_route","function":0}],
        "boundary":"checked_rust_scalars"
    }"#;
    let mut bindings: serde_json::Value = serde_json::from_slice(super::FIXTURE_BINDINGS).unwrap();
    bindings["imports"]["open_saved"] = serde_json::json!(["./fixture-host.mjs", "open_saved"]);
    bindings["host_signatures"]["open_saved"] = serde_json::json!([["text"], "?{value:u32}"]);
    let bindings = serde_json::to_vec(&bindings).unwrap();
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_ROUTE_STORAGE_FIXTURES").unwrap());
    for (name, profile) in [
        ("host", PointerWidth::Bits64),
        ("wasm32", PointerWidth::Bits32),
    ] {
        let input = fs::read(stage.join(format!("route-storage-{name}.llbc"))).unwrap();
        let (unit, _) =
            llbc_emit_js::compilation::compile_hosted_llbc_wire(&input, manifest, &bindings)
                .unwrap();
        assert_eq!(unit.profile(), profile);
        let writes = unit
            .functions()
            .iter()
            .flat_map(|function| &function.ir().blocks)
            .flat_map(|block| &block.instructions)
            .filter(|row| matches!(row.operation, Operation::RecordWrite { field: 1, .. }))
            .count();
        assert_eq!(writes, 1);
        verify_core(&unit);
    }
}
