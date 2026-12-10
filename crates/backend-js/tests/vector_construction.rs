//! Handbuilt Core/native JS only. Test-only private exports do not add a vector ABI.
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
fn block(
    parameters: Vec<(ValueId, Type)>,
    instructions: Vec<Instruction>,
    terminator: Terminator,
) -> Block {
    Block {
        parameters,
        instructions,
        terminator,
    }
}
fn empty(element: VectorElement) -> Function {
    Function {
        parameters: vec![],
        result: Type::Vector(element),
        blocks: vec![block(
            vec![],
            vec![ins(0, Operation::VectorEmpty(element))],
            Terminator::Return(v(0)),
        )],
    }
}
fn unit_control() -> Function {
    Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![block(
            vec![],
            vec![ins(0, Operation::Literal(Value::Unit))],
            Terminator::Return(v(0)),
        )],
    }
}
fn check_empty(value: Value, expected: VectorElement) {
    let Value::Vector { element, elements } = value else {
        panic!("expected typed vector")
    };
    assert_eq!(element, expected);
    assert!(elements.is_empty());
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));{checks};console.log('PRIVATE EMPTY VECTOR PASS');"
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
    assert_eq!(result.stdout, b"PRIVATE EMPTY VECTOR PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
const FRESH_CHECK: &str = "for(let i=0;i<3;i++){const a=m.inspect(),b=m.inspect();assert(Array.isArray(a));assert.deepEqual(a,[]);assert.deepEqual(b,[]);assert.notEqual(a,b);a.push('test-only native mutation');assert.deepEqual(b,[]);assert.deepEqual(m.inspect(),[]);}";
#[test]
fn scalar_and_string_empty_vectors_are_typed_and_fresh_on_every_private_evaluation() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [
            VectorElement::Bool,
            VectorElement::UInt(UInt::U8),
            VectorElement::UInt(UInt::U32),
            VectorElement::UInt(UInt::Usize),
            VectorElement::String,
        ] {
            let function = empty(element).validate(profile).unwrap();
            check_empty(function.execute_with_fuel(&[], 20).unwrap(), element);
            let private = backend_js::lower_scalar_private(&function).unwrap();
            assert!(private.module.scopes().unresolved.is_empty());
            // Test-only export; the production public vector signature is refused below.
            node(
                &format!(
                    "{}\nexport{{{} as inspect}};",
                    private.module.source(),
                    private.entry_name
                ),
                FRESH_CHECK,
            );
        }
    }
}
fn private_program(element: VectorElement) -> Vec<Function> {
    let ty = Type::Vector(element);
    vec![
        Function {
            parameters: vec![Type::Bool],
            result: ty,
            blocks: vec![
                block(
                    vec![(v(0), Type::Bool)],
                    vec![],
                    Terminator::Branch {
                        condition: v(0),
                        yes: Edge {
                            target: BlockId(1),
                            arguments: vec![],
                        },
                        no: Edge {
                            target: BlockId(2),
                            arguments: vec![],
                        },
                    },
                ),
                block(
                    vec![],
                    vec![ins(10, Operation::VectorEmpty(element))],
                    Terminator::Jump(Edge {
                        target: BlockId(3),
                        arguments: vec![v(10)],
                    }),
                ),
                block(
                    vec![],
                    vec![ins(
                        20,
                        Operation::Call {
                            function: FunctionId(2),
                            arguments: vec![],
                        },
                    )],
                    Terminator::Jump(Edge {
                        target: BlockId(3),
                        arguments: vec![v(20)],
                    }),
                ),
                block(
                    vec![(v(30), ty)],
                    vec![ins(
                        31,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(30)],
                        },
                    )],
                    Terminator::Return(v(31)),
                ),
            ],
        },
        Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![block(
                vec![(v(0), ty)],
                vec![ins(1, Operation::Copy(v(0)))],
                Terminator::Return(v(1)),
            )],
        },
        empty(element),
        unit_control(),
    ]
}
fn record_layout() -> RecordLayout {
    RecordLayout {
        fields: vec![RecordField {
            name: "raw".into(),
            ty: Type::UInt(UInt::U32),
        }],
    }
}
#[test]
fn scalar_and_record_vector_tags_cross_private_edges_copies_and_closed_calls() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [
            VectorElement::UInt(UInt::U32),
            VectorElement::Record(RecordId(0)),
        ] {
            let records = if matches!(element, VectorElement::Record(_)) {
                vec![record_layout()]
            } else {
                vec![]
            };
            let unit = CompilationUnit::validate_with_records(
                private_program(element),
                vec![Export {
                    name: "control".into(),
                    function: FunctionId(3),
                }],
                Boundary::CheckedRustScalars,
                profile,
                records,
            )
            .unwrap();
            for flag in [true, false] {
                check_empty(
                    unit.execute(FunctionId(0), &[Value::Bool(flag)], 100)
                        .unwrap(),
                    element,
                );
            }
            let module = backend_js::lower_unit(&unit).unwrap();
            // Only Unit control is publicly exported. Inspect the first private function
            // through an explicit test adapter, following existing private-string tests.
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
            assert_eq!(kernels.len(), 4);
            let source = format!("{}\nexport{{{} as inspect}};", module.source(), kernels[0]);
            node(
                &source,
                "for(const flag of [true,false]){const a=m.inspect(flag),b=m.inspect(flag);assert.deepEqual(a,[]);assert.notEqual(a,b);a.push('test adapter only');assert.deepEqual(b,[]);assert.deepEqual(m.inspect(flag),[]);}assert.equal(m.control(),undefined);",
            );
        }
    }
}
#[test]
fn vector_outputs_and_fields_convert_while_inputs_literals_and_comparisons_stay_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let element = VectorElement::Bool;
        let ty = Type::Vector(element);
        let returned = CompilationUnit::validate(
            vec![empty(element)],
            vec![Export {
                name: "output".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
        )
        .unwrap();
        node(
            backend_js::lower_unit(&returned).unwrap().source(),
            "assert.deepEqual(m.output(),[]);assert.notEqual(m.output(),m.output());",
        );
        let function = Function {
            parameters: vec![ty],
            result: Type::Unit,
            blocks: vec![block(
                vec![(v(0), ty)],
                vec![ins(1, Operation::Literal(Value::Unit))],
                Terminator::Return(v(1)),
            )],
        };
        let input = CompilationUnit::validate(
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
            backend_js::lower_unit(&input).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
        let records = vec![RecordLayout {
            fields: vec![RecordField {
                name: "items".into(),
                ty,
            }],
        }];
        let unit = CompilationUnit::validate_with_records(
            vec![unit_control()],
            vec![Export {
                name: "control".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            records,
        )
        .unwrap();
        node(
            backend_js::lower_unit(&unit).unwrap().source(),
            "assert.equal(m.control(),undefined);",
        );
        let compared = Function {
            parameters: vec![],
            result: Type::Bool,
            blocks: vec![block(
                vec![],
                vec![
                    ins(0, Operation::VectorEmpty(element)),
                    ins(
                        1,
                        Operation::Compare {
                            ty,
                            op: Comparison::Equal,
                            left: v(0),
                            right: v(0),
                        },
                    ),
                ],
                Terminator::Return(v(1)),
            )],
        };
        assert!(compared.validate(profile).is_err());
        let literal = Function {
            parameters: vec![],
            result: ty,
            blocks: vec![block(
                vec![],
                vec![ins(
                    0,
                    Operation::Literal(Value::Vector {
                        element,
                        elements: vec![].into(),
                    }),
                )],
                Terminator::Return(v(0)),
            )],
        };
        assert!(literal.validate(profile).is_err());
        let narrow = Function {
            parameters: vec![],
            result: Type::UInt(UInt::U32),
            blocks: vec![block(
                vec![],
                vec![
                    ins(0, Operation::VectorEmpty(element)),
                    ins(
                        1,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 7,
                        }),
                    ),
                ],
                Terminator::Return(v(1)),
            )],
        }
        .validate(profile)
        .unwrap();
        assert!(matches!(
            backend_js::lower_checked_u32_add(&narrow, "value"),
            Err(backend_js::LoweringError::UnsupportedOperation(ValueId(0)))
        ));
    }
}
