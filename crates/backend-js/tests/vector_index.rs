//! Typed Core and native JS checks for owned vectors. The private exported
//! probe is a test-only bridge; it does not admit public vector parameters.
use backend_js::{LoweringError, lower_scalar_private, lower_unit};
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const U32: Type = Type::UInt(UInt::U32);
const USIZE: Type = Type::UInt(UInt::Usize);
const DETAILS: RecordId = RecordId(0);
const ROW: RecordId = RecordId(1);
const PAIR: RecordId = RecordId(2);
const ROWS: Type = Type::Vector(VectorElement::Record(ROW));
const TEXT: &str = "e\u{301}\0🦀";

fn v(id: usize) -> ValueId {
    ValueId(id)
}

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(id),
        operation,
    }
}

fn uint(value: u64) -> Operation {
    Operation::Literal(Value::UInt {
        ty: UInt::U32,
        value,
    })
}

fn field(name: &str, ty: Type) -> RecordField {
    RecordField {
        name: name.into(),
        ty,
    }
}

fn lookup(vector: usize, index: usize) -> Operation {
    Operation::VectorIndex {
        vector: v(vector),
        index: v(index),
    }
}

fn node(source: &str, checks: &str, wide: bool) {
    let script = format!(
        r#"
import assert from 'node:assert/strict';
let source = '';
for await (const chunk of process.stdin) source += chunk;
const m = await import('data:text/javascript,' + encodeURIComponent(source));
const wide = process.argv[1] === 'wide';
const rustPanic = error => error.constructor === Error && error.message === 'Rust panic';
{checks}
"#
    );
    let mut child = Command::new("node")
        .args([
            "--input-type=module",
            "-e",
            &script,
            if wide { "wide" } else { "narrow" },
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
        .write_all(source.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn owned_index_observes_length_before_lookup_and_never_converts() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let vector = Type::Vector(VectorElement::UInt(UInt::U32));
        let function = Function {
            parameters: vec![vector, USIZE],
            result: U32,
            blocks: vec![Block {
                parameters: vec![(v(0), vector), (v(1), USIZE)],
                instructions: vec![instruction(2, lookup(0, 1))],
                terminator: Terminator::Return(v(2)),
            }],
        };
        let private = lower_scalar_private(&function.clone().validate(profile).unwrap()).unwrap();
        assert_eq!(private.module.scopes().unresolved, ["Error"]);
        let source = format!(
            "{}\nexport {{ {} as read }};",
            private.module.source(),
            private.entry_name
        );
        node(
            &source,
            r#"
const trace = [];
const values = Object.freeze([10, 20, 30]);
const observed = new Proxy(values, {get(target, key, receiver) {
  trace.push(key);
  return Reflect.get(target, key, receiver);
}});
const originalNumber = globalThis.Number;
globalThis.Number = () => { throw Error('unexpected Number conversion'); };
try {
  const positions = wide ? [0, 1, 2n] : [0, 1, 2];
  for (const [expectedIndex, index] of positions.entries()) {
    assert.equal(m.read(observed, index), values[expectedIndex]);
    assert.deepEqual(trace.splice(0), ['length', String(expectedIndex)]);
  }
  for (const invalid of wide ? [3, 9007199254740993n, 18446744073709551615n] : [3, 4294967295]) {
    assert.throws(() => m.read(observed, invalid), rustPanic);
    assert.deepEqual(trace.splice(0), ['length']);
  }
  assert.throws(() => m.read(Object.freeze([]), 0), rustPanic);
} finally {
  globalThis.Number = originalNumber;
}
assert.deepEqual(values, [10, 20, 30]);
"#,
            profile == PointerWidth::Bits64,
        );

        let forged_export = CompilationUnit::validate(
            vec![function],
            vec![Export {
                name: "read".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        assert_eq!(
            lower_unit(&forged_export).unwrap_err(),
            LoweringError::UnsupportedSignature
        );
    }
}

fn record_fixture(profile: PointerWidth) -> CompilationUnit {
    let entry = Function {
        parameters: vec![USIZE],
        result: Type::Record(PAIR),
        blocks: vec![Block {
            parameters: vec![(v(0), USIZE)],
            instructions: vec![
                instruction(1, Operation::Literal(Value::Str(TEXT.into()))),
                instruction(2, Operation::StringFromStr(v(1))),
                instruction(3, uint(5)),
                instruction(
                    4,
                    Operation::Record {
                        record: DETAILS,
                        fields: vec![v(3), v(2)],
                    },
                ),
                instruction(
                    5,
                    Operation::Record {
                        record: ROW,
                        fields: vec![v(4)],
                    },
                ),
                instruction(6, uint(17)),
                instruction(
                    7,
                    Operation::Record {
                        record: DETAILS,
                        fields: vec![v(6), v(2)],
                    },
                ),
                instruction(
                    8,
                    Operation::Record {
                        record: ROW,
                        fields: vec![v(7)],
                    },
                ),
                instruction(9, Operation::VectorEmpty(VectorElement::Record(ROW))),
                instruction(
                    10,
                    Operation::VectorAppend {
                        vector: v(9),
                        value: v(5),
                    },
                ),
                instruction(
                    11,
                    Operation::VectorAppend {
                        vector: v(10),
                        value: v(8),
                    },
                ),
                instruction(
                    12,
                    Operation::Call {
                        function: FunctionId(1),
                        arguments: vec![v(11), v(0)],
                    },
                ),
            ],
            terminator: Terminator::Return(v(12)),
        }],
    };
    let private = Function {
        parameters: vec![ROWS, USIZE],
        result: Type::Record(PAIR),
        blocks: vec![Block {
            parameters: vec![(v(0), ROWS), (v(1), USIZE)],
            instructions: vec![
                instruction(2, lookup(0, 1)),
                instruction(
                    3,
                    Operation::RecordAllocate {
                        value: v(2),
                        access: RecordAccess::ReadWrite,
                    },
                ),
                instruction(
                    4,
                    Operation::RecordProject {
                        record: v(3),
                        field: 0,
                    },
                ),
                instruction(5, uint(99)),
                instruction(
                    6,
                    Operation::RecordWrite {
                        record: v(4),
                        field: 0,
                        value: v(5),
                    },
                ),
                instruction(7, Operation::RecordSnapshot(v(3))),
                instruction(8, lookup(0, 1)),
                instruction(
                    9,
                    Operation::Record {
                        record: PAIR,
                        fields: vec![v(7), v(8)],
                    },
                ),
            ],
            terminator: Terminator::Return(v(9)),
        }],
    };
    CompilationUnit::validate_with_records(
        vec![entry, private],
        vec![Export {
            name: "copy".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![
            RecordLayout {
                fields: vec![field("count", U32), field("title", Type::String)],
            },
            RecordLayout {
                fields: vec![field("details", Type::Record(DETAILS))],
            },
            RecordLayout {
                fields: vec![
                    field("changed", Type::Record(ROW)),
                    field("original", Type::Record(ROW)),
                ],
            },
        ],
    )
    .unwrap()
}

fn record_value(count: u64) -> Value {
    Value::record(
        ROW,
        vec![Value::record(
            DETAILS,
            vec![
                Value::UInt {
                    ty: UInt::U32,
                    value: count,
                },
                Value::String(TEXT.into()),
            ],
        )],
    )
}

#[test]
fn indexing_nested_records_yields_values_and_explicit_storage_mutation_does_not_alias() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = record_fixture(profile);
        let mut forged_storage: Vec<_> = unit.functions().iter().map(|f| f.ir().clone()).collect();
        forged_storage[1].blocks[0].instructions[1].operation = Operation::Copy(v(2));
        let denied = CompilationUnit::validate_with_records(
            forged_storage,
            unit.exports().to_vec(),
            Boundary::CheckedRustScalars,
            profile,
            unit.records().to_vec(),
        );
        assert_eq!(
            denied.unwrap_err(),
            UnitError::Function {
                function: FunctionId(1),
                error: ValidationError::ExpectedRecordReference(v(3)),
            },
        );
        for (index, count) in [(0, 5), (1, 17)] {
            assert_eq!(
                unit.execute(
                    FunctionId(0),
                    &[Value::UInt {
                        ty: UInt::Usize,
                        value: index
                    }],
                    100
                ),
                Ok(Value::record(
                    PAIR,
                    vec![record_value(99), record_value(count)]
                )),
            );
        }
        let module = lower_unit(&unit).unwrap();
        node(
            module.source(),
            r#"
const row = count => ({details: {count, title:'e\u0301\u0000🦀'}});
for (const [index, value] of [[0,5], [1,17]]) {
  const result = m.copy(wide ? BigInt(index) : index);
  assert.deepEqual(result, {changed:row(99), original:row(value)});
  result.changed.details.title = 'test mutation';
  assert.deepEqual(result.original, row(value));
  assert.deepEqual(m.copy(index), {changed:row(99), original:row(value)});
}
assert.throws(() => m.copy(2), rustPanic);
assert.throws(() => m.copy(wide ? 18446744073709551615n : 4294967295), rustPanic);
const forged = new Proxy([], {get() { throw Error('public input accessed the vector'); }});
assert.throws(() => m.copy(forged), {name:'RangeError', message:'Expected a Rust usize'});
"#,
            profile == PointerWidth::Bits64,
        );
    }
}
