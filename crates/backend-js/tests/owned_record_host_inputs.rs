use backend_js::{
    CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets, HostImport, LoweringError,
    lower_unit, lower_unit_with_checked_host_targets, lower_unit_with_host_imports,
};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
    sync::Arc,
};

const U32: Type = Type::UInt(UInt::U32);
const ROW: RecordId = RecordId(0);
const META: RecordId = RecordId(1);
const SNAPSHOT: RecordId = RecordId(2);
const SAVE: HostCapabilityId = HostCapabilityId(0);
const OPEN: HostCapabilityId = HostCapabilityId(1);
const TITLE: &str = "e\u{301}\0🦀";

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}

fn layout(fields: &[(&str, Type)]) -> RecordLayout {
    RecordLayout {
        fields: fields
            .iter()
            .map(|&(name, ty)| RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
    }
}

fn checked(id: HostCapabilityId, specifier: &str) -> CheckedOwnedRecordImport<'_> {
    CheckedOwnedRecordImport {
        capability: id,
        specifier,
        exported_name: "save",
    }
}

fn fixture(storage: bool, wire: bool) -> CompilationUnit {
    let mut instructions = vec![
        instruction(1, Operation::Literal(Value::Str("todos".into()))),
        instruction(2, Operation::Literal(Value::Str(Arc::from(TITLE)))),
        instruction(3, Operation::StringFromStr(ValueId(2))),
        instruction(
            4,
            Operation::Literal(Value::UInt {
                ty: UInt::U32,
                value: 7,
            }),
        ),
        instruction(5, Operation::Literal(Value::Bool(false))),
        instruction(
            6,
            Operation::Record {
                record: ROW,
                fields: vec![ValueId(4), ValueId(5), ValueId(3)],
            },
        ),
        instruction(7, Operation::VectorEmpty(VectorElement::Record(ROW))),
        instruction(
            8,
            Operation::VectorAppend {
                vector: ValueId(7),
                value: ValueId(6),
            },
        ),
        instruction(
            9,
            Operation::VectorAppend {
                vector: ValueId(8),
                value: ValueId(6),
            },
        ),
        instruction(10, Operation::VectorEmpty(VectorElement::String)),
        instruction(
            11,
            Operation::VectorAppend {
                vector: ValueId(10),
                value: ValueId(3),
            },
        ),
        instruction(
            12,
            Operation::Record {
                record: META,
                fields: vec![ValueId(11)],
            },
        ),
        instruction(
            13,
            Operation::Record {
                record: SNAPSHOT,
                fields: vec![ValueId(4), ValueId(9), ValueId(12)],
            },
        ),
    ];
    let owned = if storage {
        instructions.push(instruction(
            14,
            Operation::RecordAllocate {
                value: ValueId(13),
                access: RecordAccess::ReadWrite,
            },
        ));
        instructions.push(instruction(15, Operation::RecordSnapshot(ValueId(14))));
        ValueId(15)
    } else {
        ValueId(13)
    };
    let mut capabilities = vec![HostCapability {
        name: "save".into(),
        parameters: vec![Type::Str, Type::Record(SNAPSHOT), Type::Bool],
        result: Type::Unit,
    }];
    if wire {
        instructions.push(instruction(
            18,
            Operation::HostCall {
                capability: OPEN,
                arguments: vec![ValueId(1)],
            },
        ));
        capabilities.push(HostCapability {
            name: "open".into(),
            parameters: vec![Type::Str],
            result: Type::OptionalWireRecord(SNAPSHOT),
        });
    }
    for id in [16, 17] {
        instructions.push(instruction(
            id,
            Operation::HostCall {
                capability: SAVE,
                arguments: vec![ValueId(1), owned, ValueId(0)],
            },
        ));
    }
    CompilationUnit::validate_with_hosts(
        vec![Function {
            parameters: vec![Type::Bool],
            result: Type::Record(SNAPSHOT),
            blocks: vec![Block {
                parameters: vec![(ValueId(0), Type::Bool)],
                instructions,
                terminator: Terminator::Return(owned),
            }],
        }],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![
            layout(&[
                ("id", U32),
                ("completed", Type::Bool),
                ("title", Type::String),
            ]),
            layout(&[("tags", Type::Vector(VectorElement::String))]),
            layout(&[
                ("next_id", U32),
                ("tasks", Type::Vector(VectorElement::Record(ROW))),
                ("meta", Type::Record(META)),
            ]),
        ],
        vec![],
        capabilities,
    )
    .unwrap()
}

fn expected_value() -> Value {
    let number = Value::UInt {
        ty: UInt::U32,
        value: 7,
    };
    let title = Value::String(Arc::from(TITLE));
    let row = Value::record(ROW, vec![number.clone(), Value::Bool(false), title.clone()]);
    let tasks = Value::vector(VectorElement::Record(ROW), vec![row.clone(), row]);
    let meta = Value::record(
        META,
        vec![Value::vector(VectorElement::String, vec![title])],
    );
    Value::record(SNAPSHOT, vec![number, tasks, meta])
}

#[derive(Default)]
struct RecordingHost {
    observed: Vec<Vec<Value>>,
}

impl Host for RecordingHost {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        assert_eq!(capability.name, "save");
        self.observed.push(arguments.to_vec());
        match arguments[2] {
            Value::Bool(true) => Err(HostFailure {
                message: "fixture failure".into(),
            }),
            Value::Bool(false) => Ok(Value::Unit),
            _ => unreachable!("validated host invocation"),
        }
    }
}

#[test]
fn reference_host_receives_owned_record_values_and_observes_first_failure() {
    for storage in [false, true] {
        let unit = fixture(storage, false);
        let mut storage = unit.record_storage();
        let mut host = RecordingHost::default();
        let expected = expected_value();
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[Value::Bool(false)],
                100,
                &mut storage,
                &mut host,
            ),
            Ok(expected.clone())
        );
        assert_eq!(
            host.observed,
            vec![
                vec![
                    Value::Str("todos".into()),
                    expected.clone(),
                    Value::Bool(false)
                ];
                2
            ]
        );
        host.observed.clear();
        assert_eq!(
            unit.execute_with_host(
                FunctionId(0),
                &[Value::Bool(true)],
                100,
                &mut storage,
                &mut host,
            ),
            Err(ExecutionError::HostFailure {
                capability: SAVE,
                error: HostFailure {
                    message: "fixture failure".into()
                },
            })
        );
        assert_eq!(
            host.observed,
            [vec![
                Value::Str("todos".into()),
                expected,
                Value::Bool(true)
            ]]
        );
    }
}

#[test]
fn authorized_oxc_host_gets_fresh_named_records_arrays_and_text_once_per_call() {
    use std::fmt::Write as _;
    let mut specifier = String::from("data:text/javascript,");
    let host_source = r#"
export function open(key) {
  observeOpen(key);
  return null;
}
export function save(key, snapshot, fail) {
  observe(key, snapshot);
  snapshot.next_id = -1;
  snapshot.tasks[0].title = "changed";
  snapshot.tasks[1].completed = true;
  snapshot.tasks.push(null);
  snapshot.meta.tags[0] = "changed";
  snapshot.meta.tags.push("extra");
  if (fail) throw originalError;
}"#;
    for byte in host_source.bytes() {
        write!(&mut specifier, "%{byte:02X}").unwrap();
    }
    let script = r#"
import assert from 'node:assert/strict';
let js = '';
for await (const chunk of process.stdin) js += chunk;
const { run } = await import('data:text/javascript,' + encodeURIComponent(js));
const title = 'e\u0301\u0000🦀';
const row = {id: 7, completed: false, title};
const expected = {next_id: 7, tasks: [row, row], meta: {tags: [title]}};
const observations = [];
const effects = [];
const withWire = process.argv[1] === 'wire';
globalThis.observeOpen = key => {
  assert.equal(key, 'todos');
  effects.push('open');
};
globalThis.originalError = new TypeError('original exception');
globalThis.observe = (key, value) => {
  assert.equal(key, 'todos');
  assert.deepEqual(value, expected);
  assert.deepEqual(Object.keys(value), ['next_id', 'tasks', 'meta']);
  assert.deepEqual(Object.keys(value.tasks[0]), ['id', 'completed', 'title']);
  assert.equal(Object.getPrototypeOf(value), Object.prototype);
  assert.equal(Object.getPrototypeOf(value.meta), Object.prototype);
  assert(Array.isArray(value.tasks));
  assert(Array.isArray(value.meta.tags));
  assert.notEqual(value.tasks[0], value.tasks[1]);
  for (const old of observations) {
    assert.notEqual(value, old);
    assert.notEqual(value.tasks, old.tasks);
    assert.notEqual(value.tasks[0], old.tasks[0]);
    assert.notEqual(value.meta.tags, old.meta.tags);
  }
  observations.push(value);
  effects.push('save');
};
const result = run(false);
assert.deepEqual(result, expected);
assert.equal(observations.length, 2);
assert.notEqual(result, observations[0]);
assert.notEqual(result.tasks, observations[1].tasks);
assert.throws(() => run(true), error => error === originalError);
assert.equal(observations.length, 3);
assert.deepEqual(result, expected);
assert.deepEqual(effects, withWire ? ['open', 'save', 'save', 'open', 'save'] : ['save', 'save', 'save']);
"#;
    for (storage, wire) in [(false, false), (true, false), (true, true)] {
        let unit = fixture(storage, wire);
        let wire_imports = [CheckedWireImport {
            capability: OPEN,
            specifier: &specifier,
            exported_name: "open",
        }];
        let generated = lower_unit_with_checked_host_targets(
            &unit,
            &[],
            &[checked(SAVE, &specifier)],
            wire.then_some(CheckedWireTargets {
                imports: &wire_imports,
                fields: &[],
            }),
        )
        .unwrap();
        let mut child = Command::new("node")
            .args([
                "--input-type=module",
                "-e",
                script,
                if wire { "wire" } else { "owned" },
            ])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(generated.source().as_bytes())
            .unwrap();
        let observed = child.wait_with_output().unwrap();
        assert!(
            observed.status.success(),
            "{}",
            String::from_utf8_lossy(&observed.stderr)
        );
        assert!(observed.stderr.is_empty());
    }
}

fn unrelated_unit(
    capability: HostCapability,
    records: Vec<RecordLayout>,
) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_hosts(
        vec![Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![instruction(0, Operation::Literal(Value::Unit))],
                terminator: Terminator::Return(ValueId(0)),
            }],
        }],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        records,
        vec![],
        vec![capability],
    )
}

#[test]
fn structural_host_calls_require_unique_explicit_authority() {
    let unit = fixture(false, false);
    let ordinary = HostImport {
        capability: SAVE,
        specifier: "./checked.mjs",
        exported_name: "save",
    };
    assert_eq!(
        lower_unit(&unit).unwrap_err(),
        LoweringError::UnsupportedOperation(ValueId(16))
    );
    assert_eq!(
        lower_unit_with_host_imports(&unit, &[ordinary]).unwrap_err(),
        LoweringError::UnsupportedHostSignature(SAVE)
    );
    assert_eq!(
        lower_unit_with_checked_host_targets(
            &unit,
            &[],
            &[
                checked(SAVE, "./checked.mjs"),
                checked(SAVE, "./different.mjs"),
            ],
            None
        )
        .unwrap_err(),
        LoweringError::InvalidHostImport(SAVE)
    );
    assert_eq!(
        lower_unit_with_checked_host_targets(
            &unit,
            &[],
            &[checked(HostCapabilityId(7), "./checked.mjs"),],
            None
        )
        .unwrap_err(),
        LoweringError::InvalidHostImport(HostCapabilityId(7))
    );
    let wire = CheckedWireImport {
        capability: SAVE,
        specifier: "./wire.mjs",
        exported_name: "open",
    };
    assert_eq!(
        lower_unit_with_checked_host_targets(
            &unit,
            &[],
            &[checked(SAVE, "./checked.mjs")],
            Some(CheckedWireTargets {
                imports: &[wire],
                fields: &[]
            }),
        )
        .unwrap_err(),
        LoweringError::InvalidHostImport(SAVE)
    );
}

#[test]
fn checked_owned_mapping_refuses_wire_bare_vectors_non_persistence_fields_and_structural_results() {
    for (parameters, result, field) in [
        (vec![U32], Type::Unit, U32),
        (
            vec![Type::Record(ROW), Type::WireRecord(ROW)],
            Type::Unit,
            U32,
        ),
        (
            vec![Type::Record(ROW), Type::Vector(VectorElement::String)],
            Type::Unit,
            U32,
        ),
        (vec![Type::Record(ROW)], Type::Record(ROW), U32),
        (vec![Type::Record(ROW)], Type::OptionalRecord(ROW), U32),
        (vec![Type::Record(ROW)], Type::OptionalWireRecord(ROW), U32),
        (vec![Type::Record(ROW)], Type::Unit, Type::UInt(UInt::Usize)),
        (
            vec![Type::Record(ROW)],
            Type::Unit,
            Type::Vector(VectorElement::UInt(UInt::U8)),
        ),
        (
            vec![Type::Record(ROW)],
            Type::Unit,
            Type::Option(core_ir::OptionPayload::UInt(core_ir::UInt::U32)),
        ),
    ] {
        let capability = HostCapability {
            name: "save".into(),
            parameters,
            result,
        };
        let unit = unrelated_unit(capability, vec![layout(&[("value", field)])]).unwrap();
        assert_eq!(
            lower_unit_with_checked_host_targets(
                &unit,
                &[],
                &[checked(SAVE, "./checked.mjs")],
                None,
            )
            .unwrap_err(),
            LoweringError::UnsupportedHostSignature(SAVE)
        );
    }

    let borrowed = Type::RecordRef {
        record: ROW,
        access: RecordAccess::ReadOnly,
    };
    let capability = HostCapability {
        name: "save".into(),
        parameters: vec![borrowed],
        result: Type::Unit,
    };
    assert_eq!(
        unrelated_unit(capability, vec![layout(&[("id", U32)])]).unwrap_err(),
        UnitError::Host(HostCapabilityError::BorrowedStorage {
            capability: SAVE,
            ty: borrowed
        })
    );
}

#[test]
fn unused_owned_authority_emits_no_import_or_new_code() {
    let unit = unrelated_unit(
        HostCapability {
            name: "save".into(),
            parameters: vec![Type::Record(ROW)],
            result: Type::Unit,
        },
        vec![layout(&[("id", U32)])],
    )
    .unwrap();
    let old = lower_unit(&unit).unwrap();
    let explicit =
        lower_unit_with_checked_host_targets(&unit, &[], &[checked(SAVE, "./absent.mjs")], None)
            .unwrap();
    assert_eq!(explicit.source(), old.source());
}
