use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const COUNT: Type = Type::UInt(UInt::U32);
const RECORD: RecordId = RecordId(0);
const OPTIONAL: Type = Type::OptionalRecord(RECORD);

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().copied().map(ValueId).collect(),
    }
}
fn count(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
fn build(function: Function, profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        vec![function],
        vec![Export {
            name: "pick".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "value".into(),
                ty: COUNT,
            }],
        }],
    )
    .unwrap()
}

fn selector(backwards: bool) -> Function {
    let some = Block {
        parameters: vec![(ValueId(6), Type::Record(RECORD))],
        instructions: vec![instruction(
            7,
            Operation::RecordField {
                record: ValueId(6),
                field: 0,
            },
        )],
        terminator: Terminator::Return(ValueId(7)),
    };
    let matcher = Block {
        parameters: vec![(ValueId(5), OPTIONAL)],
        instructions: vec![],
        terminator: Terminator::MatchOptionalRecord {
            option: ValueId(5),
            some: edge(if backwards { 3 } else { 4 }, &[]),
            none: edge(5, &[]),
        },
    };
    let matching_block = if backwards { 4 } else { 3 };
    let mut blocks = vec![
        Block {
            parameters: vec![(ValueId(0), Type::Bool), (ValueId(1), COUNT)],
            instructions: vec![],
            terminator: Terminator::Branch {
                condition: ValueId(0),
                yes: edge(1, &[1]),
                no: edge(2, &[]),
            },
        },
        Block {
            parameters: vec![(ValueId(2), COUNT)],
            instructions: vec![
                instruction(
                    3,
                    Operation::Record {
                        record: RECORD,
                        fields: vec![ValueId(2)],
                    },
                ),
                instruction(4, Operation::OptionalRecordSome(ValueId(3))),
            ],
            terminator: Terminator::Jump(edge(matching_block, &[4])),
        },
        Block {
            parameters: vec![],
            instructions: vec![instruction(8, Operation::OptionalRecordNone(RECORD))],
            terminator: Terminator::Jump(edge(matching_block, &[8])),
        },
    ];
    blocks.extend(if backwards {
        [some, matcher]
    } else {
        [matcher, some]
    });
    blocks.push(Block {
        parameters: vec![],
        instructions: vec![instruction(9, Operation::Literal(count(23)))],
        terminator: Terminator::Return(ValueId(9)),
    });
    Function {
        parameters: vec![Type::Bool, COUNT],
        result: COUNT,
        blocks,
    }
}

fn run_node(source: &str, script: &str) {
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
        .write_all(source.as_bytes())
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
fn optional_record_dispatch_matches_core_in_forward_and_backward_code() {
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
const {pick} = await import('data:text/javascript,' + encodeURIComponent(src));
assert.equal(pick(true, 0), 0);
assert.equal(pick(true, -0), -0);
assert.equal(pick(true, 4294967295), 4294967295);
assert.equal(pick(false, 44), 23);
assert.throws(() => pick(1, 44), {name: 'TypeError', message: 'Expected a Rust bool'});
"#;
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for backwards in [false, true] {
            let unit = build(selector(backwards), profile);
            for (flag, argument, expected) in [
                (true, 0, 0),
                (true, u64::from(u32::MAX), u64::from(u32::MAX)),
                (false, 44, 23),
            ] {
                assert_eq!(
                    unit.execute(FunctionId(0), &[Value::Bool(flag), count(argument)], 20),
                    Ok(count(expected)),
                );
            }
            let result = backend_js::lower_unit(&unit).unwrap();
            run_node(result.source(), script);
        }
    }
}

#[test]
fn optional_records_remain_private_at_the_public_boundary() {
    let function = Function {
        parameters: vec![],
        result: OPTIONAL,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(0, Operation::OptionalRecordNone(RECORD))],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let unit = build(function, PointerWidth::Bits64);
    assert!(matches!(
        backend_js::lower_unit(&unit),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
}

#[test]
fn optional_match_with_an_implicit_payload_still_checks_the_full_byte_index() {
    let index = Type::UInt(UInt::Usize);
    let byte = Type::UInt(UInt::U8);
    let function = Function {
        parameters: vec![Type::ByteSlice, index],
        result: byte,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::ByteSlice), (ValueId(1), index)],
                instructions: vec![
                    instruction(2, Operation::Literal(count(1))),
                    instruction(
                        3,
                        Operation::Record {
                            record: RECORD,
                            fields: vec![ValueId(2)],
                        },
                    ),
                    instruction(4, Operation::OptionalRecordSome(ValueId(3))),
                ],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(4),
                    some: edge(1, &[0, 1]),
                    none: edge(2, &[]),
                },
            },
            Block {
                parameters: vec![
                    (ValueId(5), Type::Record(RECORD)),
                    (ValueId(6), Type::ByteSlice),
                    (ValueId(7), index),
                ],
                instructions: vec![instruction(
                    8,
                    Operation::ByteSliceGet {
                        slice: ValueId(6),
                        index: ValueId(7),
                    },
                )],
                terminator: Terminator::Return(ValueId(8)),
            },
            Block {
                parameters: vec![],
                instructions: vec![instruction(
                    9,
                    Operation::Literal(Value::UInt {
                        ty: UInt::U8,
                        value: 0,
                    }),
                )],
                terminator: Terminator::Return(ValueId(9)),
            },
        ],
    };
    let unit = build(function, PointerWidth::Bits64);
    let result = backend_js::lower_unit(&unit).unwrap();
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
const {pick} = await import('data:text/javascript,' + encodeURIComponent(src));
const bytes = Uint8Array.of(255);
assert.equal(pick(bytes, 0), 255);
assert.throws(() => pick(bytes, 4294967296n));
"#;
    run_node(result.source(), script);
}
