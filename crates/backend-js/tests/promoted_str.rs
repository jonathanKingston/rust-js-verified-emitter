//! Handbuilt Core/private-entry adapters only: no extracted Rust or public string ABI claim.
use core_ir::*;
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn ins(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn text(value: &str) -> Value {
    Value::Str(value.into())
}
fn literal(value: &str) -> Function {
    Function {
        parameters: vec![],
        result: Type::Str,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                ins(0, Operation::Literal(text(value))),
                ins(1, Operation::Copy(v(0))),
            ],
            terminator: Terminator::Return(v(1)),
        }],
    }
}
fn expected(value: &str) -> String {
    format!(
        "String.fromCodePoint({})",
        value
            .chars()
            .map(|c| u32::from(c).to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let source='';for await(const c of process.stdin)source+=c;const m=await import('data:text/javascript,'+encodeURIComponent(source));{checks};console.log('PRIVATE STR PASS');"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", &script])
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
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"PRIVATE STR PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
#[test]
fn oxc_private_literals_and_copies_preserve_exact_unicode_contents() {
    let values = [
        "",
        "\0",
        "quotes: \"'\\\r\n\t",
        "</script><button title=\"x\">&</button>",
        "Grüße e\u{301} é 🦀 𐐷 \u{2028}\u{2029}",
    ];
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for value in values {
            let function = literal(value).validate(profile).unwrap();
            let result = function.execute_with_fuel(&[], 20).unwrap();
            assert_eq!(result, text(value));
            let private = backend_js::lower_scalar_private(&function).unwrap();
            // Test-only export of the private entry; the compiler's public lowering is
            // separately required to refuse this exact string-returning signature.
            let source = format!(
                "{}\nexport{{{} as inspect}};",
                private.module.source(),
                private.entry_name
            );
            node(
                &source,
                &format!(
                    "const value=m.inspect();assert.equal(typeof value,'string');assert.equal(value,{});assert.equal(value.length,{});assert.deepEqual([...Buffer.from(value,'utf8')],[{}]);",
                    expected(value),
                    value.encode_utf16().count(),
                    value
                        .as_bytes()
                        .iter()
                        .map(|b| b.to_string())
                        .collect::<Vec<_>>()
                        .join(",")
                ),
            );
        }
    }
}
fn unit_control() -> Function {
    Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![ins(0, Operation::Literal(Value::Unit))],
            terminator: Terminator::Return(v(0)),
        }],
    }
}
fn private_calls() -> Vec<Function> {
    vec![
        Function {
            parameters: vec![Type::Bool],
            result: Type::Str,
            blocks: vec![
                Block {
                    parameters: vec![(v(0), Type::Bool)],
                    instructions: vec![
                        ins(1, Operation::Literal(text("<main>\0🦀"))),
                        ins(2, Operation::Literal(text("quote\"\\é\u{2028}"))),
                    ],
                    terminator: Terminator::Branch {
                        condition: v(0),
                        yes: Edge {
                            target: BlockId(1),
                            arguments: vec![v(1)],
                        },
                        no: Edge {
                            target: BlockId(2),
                            arguments: vec![v(2)],
                        },
                    },
                },
                Block {
                    parameters: vec![(v(10), Type::Str)],
                    instructions: vec![
                        ins(
                            11,
                            Operation::Call {
                                function: FunctionId(1),
                                arguments: vec![v(10)],
                            },
                        ),
                        ins(12, Operation::Copy(v(11))),
                    ],
                    terminator: Terminator::Return(v(12)),
                },
                Block {
                    parameters: vec![(v(20), Type::Str)],
                    instructions: vec![
                        ins(21, Operation::Copy(v(20))),
                        ins(
                            22,
                            Operation::Call {
                                function: FunctionId(1),
                                arguments: vec![v(21)],
                            },
                        ),
                    ],
                    terminator: Terminator::Return(v(22)),
                },
            ],
        },
        Function {
            parameters: vec![Type::Str],
            result: Type::Str,
            blocks: vec![Block {
                parameters: vec![(v(0), Type::Str)],
                instructions: vec![ins(1, Operation::Copy(v(0)))],
                terminator: Terminator::Return(v(1)),
            }],
        },
    ]
}
#[test]
fn private_string_values_cross_cfg_edges_and_closed_calls() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let mut functions = private_calls();
        functions.push(unit_control());
        let unit = CompilationUnit::validate(
            functions,
            vec![Export {
                name: "control".into(),
                function: FunctionId(2),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        let module = backend_js::lower_unit(&unit).unwrap();
        // The sole public export is a Unit control. This test-only adapter names
        // the private Str entry, which normal public lowering refuses.
        let kernels: Vec<_> = module
            .source()
            .lines()
            .filter_map(|line| {
                line.trim_start()
                    .strip_prefix("function ")?
                    .split_once('(')
                    .map(|(name, _)| name)
            })
            .filter(|name| name.ends_with("_kernel"))
            .collect();
        assert_eq!(kernels.len(), 3);
        let source = format!("{}\nexport{{{} as inspect}};", module.source(), kernels[0]);
        for (flag, value) in [(true, "<main>\0🦀"), (false, "quote\"\\é\u{2028}")] {
            assert_eq!(
                unit.execute(FunctionId(0), &[Value::Bool(flag)], 100)
                    .unwrap(),
                text(value)
            );
            node(
                &source,
                &format!("assert.equal(m.inspect({flag}),{});", expected(value)),
            );
        }
    }
}
#[test]
fn public_strings_record_fields_and_comparisons_remain_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for function in [
            literal("private"),
            Function {
                parameters: vec![Type::Str],
                result: Type::Bool,
                blocks: vec![Block {
                    parameters: vec![(v(0), Type::Str)],
                    instructions: vec![ins(1, Operation::Literal(Value::Bool(true)))],
                    terminator: Terminator::Return(v(1)),
                }],
            },
        ] {
            let unit = CompilationUnit::validate(
                vec![function],
                vec![Export {
                    name: "forbidden".into(),
                    function: FunctionId(0),
                }],
                Boundary::CheckedRustScalars,
                profile,
            )
            .unwrap();
            assert_eq!(
                backend_js::lower_unit(&unit).unwrap_err(),
                backend_js::LoweringError::UnsupportedSignature
            );
        }
        let compared = Function {
            parameters: vec![],
            result: Type::Bool,
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![
                    ins(0, Operation::Literal(text("a"))),
                    ins(
                        1,
                        Operation::Compare {
                            ty: Type::Str,
                            op: Comparison::Equal,
                            left: v(0),
                            right: v(0),
                        },
                    ),
                ],
                terminator: Terminator::Return(v(1)),
            }],
        };
        assert!(compared.validate(profile).is_err());
        let record = CompilationUnit::validate_with_records(
            vec![unit_control()],
            vec![Export {
                name: "control".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![RecordLayout {
                fields: vec![RecordField {
                    name: "text".into(),
                    ty: Type::Str,
                }],
            }],
        );
        assert!(matches!(
            record,
            Err(UnitError::Records(RecordError::StringField {
                record: RecordId(0),
                field: 0
            }))
        ));
        let narrow = Function {
            parameters: vec![],
            result: Type::UInt(UInt::U32),
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![
                    ins(0, Operation::Literal(text("unused"))),
                    ins(
                        1,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 7,
                        }),
                    ),
                ],
                terminator: Terminator::Return(v(1)),
            }],
        }
        .validate(profile)
        .unwrap();
        assert!(matches!(
            backend_js::lower_checked_u32_add(&narrow, "value"),
            Err(backend_js::LoweringError::UnsupportedOperation(ValueId(0)))
        ));
    }
}
