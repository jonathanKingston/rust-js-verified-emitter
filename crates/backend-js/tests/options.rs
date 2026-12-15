use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};

const COUNT: Type = Type::UInt(UInt::U32);
const BOX: RecordId = RecordId(0);
const HOLDER: RecordId = RecordId(1);
const OPT_U32: OptionPayload = OptionPayload::UInt(UInt::U32);

fn v(id: usize) -> ValueId {
    ValueId(id)
}
fn ins(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(id),
        operation,
    }
}
fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().copied().map(ValueId).collect(),
    }
}
fn block(parameters: &[(usize, Type)], instructions: Vec<Instruction>, end: Terminator) -> Block {
    Block {
        parameters: parameters.iter().map(|&(id, ty)| (v(id), ty)).collect(),
        instructions,
        terminator: end,
    }
}
fn branch(condition: usize, yes: Edge, no: Edge) -> Terminator {
    Terminator::Branch {
        condition: v(condition),
        yes,
        no,
    }
}
fn count(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

/// `if flag { Some(make(n)) } else { None }`; `make` builds the payload.
fn wrap(payload: OptionPayload, make: Vec<Instruction>, made: usize) -> Function {
    let option = Type::Option(payload);
    Function {
        parameters: vec![Type::Bool, COUNT],
        result: option,
        blocks: vec![
            block(
                &[(0, Type::Bool), (1, COUNT)],
                vec![],
                branch(0, edge(1, &[1]), edge(2, &[])),
            ),
            block(
                &[(2, COUNT)],
                {
                    let mut body = make;
                    body.push(ins(90, Operation::OptionSome(v(made))));
                    body
                },
                Terminator::Return(v(90)),
            ),
            block(
                &[],
                vec![ins(91, Operation::OptionNone(payload))],
                Terminator::Return(v(91)),
            ),
        ],
    }
}

/// Build a private `Option<u32>`, then match it: `Some(x) => x, None => 23`.
/// With `backwards`, the Some successor precedes the match block.
fn unwrap_or(backwards: bool) -> Function {
    let option = Type::Option(OPT_U32);
    let (payload_block, match_block) = if backwards { (3, 4) } else { (4, 3) };
    let mut blocks = vec![
        block(
            &[(0, Type::Bool), (1, COUNT)],
            vec![],
            branch(0, edge(1, &[1]), edge(2, &[])),
        ),
        block(
            &[(2, COUNT)],
            vec![ins(3, Operation::OptionSome(v(2)))],
            Terminator::Jump(edge(match_block, &[3])),
        ),
        block(
            &[],
            vec![ins(4, Operation::OptionNone(OPT_U32))],
            Terminator::Jump(edge(match_block, &[4])),
        ),
    ];
    let matcher = block(
        &[(5, option)],
        vec![],
        Terminator::MatchOptionalRecord {
            option: v(5),
            some: edge(payload_block, &[]),
            none: edge(5, &[]),
        },
    );
    let payload = block(&[(6, COUNT)], vec![], Terminator::Return(v(6)));
    if backwards {
        blocks.extend([payload, matcher]);
    } else {
        blocks.extend([matcher, payload]);
    }
    blocks.push(block(
        &[],
        vec![ins(7, Operation::Literal(count(23)))],
        Terminator::Return(v(7)),
    ));
    Function {
        parameters: vec![Type::Bool, COUNT],
        result: COUNT,
        blocks,
    }
}

/// `(if flag { "a" } else { "b" }) == "a"` on borrowed text.
fn text_equal() -> Function {
    let text = |s: &str| Operation::Literal(Value::Str(s.into()));
    Function {
        parameters: vec![Type::Bool],
        result: Type::Bool,
        blocks: vec![
            block(
                &[(0, Type::Bool)],
                vec![ins(1, text("a")), ins(2, text("b"))],
                branch(0, edge(1, &[1]), edge(1, &[2])),
            ),
            block(
                &[(3, Type::Str)],
                vec![
                    ins(4, text("a")),
                    ins(
                        5,
                        Operation::Compare {
                            ty: Type::Str,
                            op: Comparison::Equal,
                            left: v(3),
                            right: v(4),
                        },
                    ),
                ],
                Terminator::Return(v(5)),
            ),
        ],
    }
}

fn layouts() -> Vec<RecordLayout> {
    vec![
        RecordLayout {
            fields: vec![RecordField {
                name: "count".into(),
                ty: COUNT,
            }],
        },
        RecordLayout {
            fields: vec![RecordField {
                name: "maybe".into(),
                ty: Type::Option(OPT_U32),
            }],
        },
    ]
}

fn program(profile: PointerWidth, backwards: bool) -> CompilationUnit {
    let functions = vec![
        wrap(OPT_U32, vec![], 2),
        unwrap_or(backwards),
        wrap(
            OptionPayload::String,
            vec![
                ins(10, Operation::Literal(Value::Str("é\0\"\\\n".into()))),
                ins(11, Operation::StringFromStr(v(10))),
            ],
            11,
        ),
        wrap(
            OptionPayload::Record(BOX),
            vec![ins(
                12,
                Operation::Record {
                    record: BOX,
                    fields: vec![v(2)],
                },
            )],
            12,
        ),
        text_equal(),
        Function {
            parameters: vec![Type::Bool, COUNT],
            result: Type::Record(HOLDER),
            blocks: vec![
                block(
                    &[(0, Type::Bool), (1, COUNT)],
                    vec![ins(
                        2,
                        Operation::Call {
                            function: FunctionId(0),
                            arguments: vec![v(0), v(1)],
                        },
                    )],
                    Terminator::Jump(edge(1, &[2])),
                ),
                block(
                    &[(3, Type::Option(OPT_U32))],
                    vec![ins(
                        4,
                        Operation::Record {
                            record: HOLDER,
                            fields: vec![v(3)],
                        },
                    )],
                    Terminator::Return(v(4)),
                ),
            ],
        },
    ];
    let names = ["wrap", "unwrapOr", "text", "boxed", "isA", "holder"];
    CompilationUnit::validate_with_records(
        functions,
        names
            .iter()
            .enumerate()
            .map(|(index, name)| Export {
                name: (*name).into(),
                function: FunctionId(index),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        profile,
        layouts(),
    )
    .unwrap()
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
        "{}\n{source}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.stderr.is_empty());
}

#[test]
fn options_use_the_default_emitter_layout_and_match_core() {
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
const m = await import('data:text/javascript,' + encodeURIComponent(src));
assert.deepEqual(m.wrap(true, 0), {value: 0});
assert.equal(m.wrap(false, 0), null);
assert.deepEqual(m.wrap(true, 4294967295), {value: 4294967295});
// Every public Option is a fresh wrapper.
assert.notEqual(m.wrap(true, 1), m.wrap(true, 1));
assert.equal(m.unwrapOr(true, 0), 0);
assert.equal(m.unwrapOr(true, 7), 7);
assert.equal(m.unwrapOr(false, 7), 23);
assert.deepEqual(m.text(true, 0), {value: 'é\0"\\\n'});
assert.equal(m.text(false, 0), null);
assert.deepEqual(m.boxed(true, 5), {value: {count: 5}});
assert.equal(m.boxed(false, 5), null);
assert.equal(m.isA(true), true);
assert.equal(m.isA(false), false);
assert.deepEqual(m.holder(true, 3), {maybe: {value: 3}});
assert.deepEqual(m.holder(false, 3), {maybe: null});
assert.throws(() => m.wrap(1, 0), {name: 'TypeError', message: 'Expected a Rust bool'});
"#;
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for backwards in [false, true] {
            let unit = program(profile, backwards);
            for (flag, n, expected) in [
                (true, 0, 0),
                (true, u64::from(u32::MAX), u64::from(u32::MAX)),
                (false, 7, 23),
            ] {
                assert_eq!(
                    unit.execute(FunctionId(1), &[Value::Bool(flag), count(n)], 40),
                    Ok(count(expected)),
                );
            }
            assert_eq!(
                unit.execute(FunctionId(5), &[Value::Bool(false), count(3)], 40),
                Ok(Value::record(
                    HOLDER,
                    vec![Value::Option {
                        payload: OPT_U32,
                        value: None
                    }]
                )),
            );
            let result = backend_js::lower_unit(&unit).unwrap();
            run_node(result.source(), script);
        }
    }
}

#[test]
fn option_parameters_and_borrowed_option_results_stay_private() {
    let option = Type::Option(OPT_U32);
    let parameter = Function {
        parameters: vec![option],
        result: Type::Bool,
        blocks: vec![block(
            &[(0, option)],
            vec![ins(1, Operation::Literal(Value::Bool(true)))],
            Terminator::Return(v(1)),
        )],
    };
    let borrowed = Function {
        parameters: vec![],
        result: Type::Option(OptionPayload::Str),
        blocks: vec![block(
            &[],
            vec![ins(0, Operation::OptionNone(OptionPayload::Str))],
            Terminator::Return(v(0)),
        )],
    };
    let private_signed = Function {
        parameters: vec![],
        result: Type::Option(OptionPayload::I32),
        blocks: vec![block(
            &[],
            vec![ins(0, Operation::OptionNone(OptionPayload::I32))],
            Terminator::Return(v(0)),
        )],
    };
    for function in [parameter, borrowed, private_signed] {
        let unit = CompilationUnit::validate(
            vec![function],
            vec![Export {
                name: "f".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
        )
        .unwrap();
        assert_eq!(
            backend_js::lower_unit(&unit).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
    }
}

#[test]
fn checked_host_optional_text_results_need_no_conversion() {
    let option = Type::Option(OptionPayload::String);
    let function = Function {
        parameters: vec![COUNT],
        result: Type::String,
        blocks: vec![
            block(
                &[(0, COUNT)],
                vec![ins(
                    1,
                    Operation::HostCall {
                        capability: HostCapabilityId(0),
                        arguments: vec![v(0)],
                    },
                )],
                Terminator::MatchOptionalRecord {
                    option: v(1),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            ),
            block(&[(2, Type::String)], vec![], Terminator::Return(v(2))),
            block(
                &[],
                vec![
                    ins(3, Operation::Literal(Value::Str("missing".into()))),
                    ins(4, Operation::StringFromStr(v(3))),
                ],
                Terminator::Return(v(4)),
            ),
        ],
    };
    let unit = CompilationUnit::validate_with_hosts(
        vec![function],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![],
        vec![],
        vec![HostCapability {
            name: "attribute".into(),
            parameters: vec![COUNT],
            result: option,
        }],
    )
    .unwrap();
    let host = "export function attribute(n) { return n === 0 ? null : { value: 'v' + n }; }";
    let specifier = format!("data:text/javascript,{}", host.replace(' ', "%20"));
    let generated = backend_js::lower_unit_with_host_imports(
        &unit,
        &[backend_js::HostImport {
            capability: HostCapabilityId(0),
            specifier: &specifier,
            exported_name: "attribute",
        }],
    )
    .unwrap();
    let script = r#"
import assert from 'node:assert/strict';
let src = '';
for await (const chunk of process.stdin) src += chunk;
const m = await import('data:text/javascript,' + encodeURIComponent(src));
assert.equal(m.read(0), 'missing');
assert.equal(m.read(4), 'v4');
"#;
    run_node(generated.source(), script);
}

#[test]
fn only_exit_local_constructors_can_return_options_from_live_inputs() {
    let option = Type::Option(OPT_U32);
    let unit = |blocks| {
        CompilationUnit::validate(
            vec![Function {
                parameters: vec![option],
                result: option,
                blocks,
            }],
            vec![Export {
                name: "result".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustOptions,
            PointerWidth::Bits64,
        )
        .unwrap()
    };
    let entry = |some, none| {
        block(
            &[(0, option)],
            vec![],
            Terminator::MatchOptionalRecord {
                option: v(0),
                some,
                none,
            },
        )
    };
    let some = block(
        &[(1, COUNT)],
        vec![ins(2, Operation::OptionSome(v(1)))],
        Terminator::Return(v(2)),
    );
    let none = block(
        &[],
        vec![ins(3, Operation::OptionNone(OPT_U32))],
        Terminator::Return(v(3)),
    );
    let owned = unit(vec![
        entry(edge(1, &[]), edge(2, &[])),
        some.clone(),
        none.clone(),
    ]);
    backend_js::lower_unit(&owned).unwrap();
    let ret = |id| block(&[(id, option)], vec![], Terminator::Return(v(id)));
    for forged in [
        vec![ret(0)],
        vec![block(
            &[(0, option)],
            vec![ins(1, Operation::Copy(v(0)))],
            Terminator::Return(v(1)),
        )],
        vec![entry(edge(1, &[]), edge(2, &[0])), some.clone(), ret(3)],
        vec![
            entry(edge(1, &[0]), edge(2, &[])),
            block(
                &[(1, COUNT), (2, option)],
                vec![ins(4, Operation::OptionSome(v(1)))],
                Terminator::Return(v(2)),
            ),
            none,
        ],
        // Validate every block, even an unreachable identity exit.
        vec![
            block(
                &[(0, option)],
                vec![ins(1, Operation::OptionNone(OPT_U32))],
                Terminator::Return(v(1)),
            ),
            ret(2),
        ],
    ] {
        assert_eq!(
            backend_js::lower_unit(&unit(forged)).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
    }
}
