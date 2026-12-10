//! Handbuilt nominal Core / Node evidence only; no public enum ABI or Rust proof.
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
fn schemas() -> Vec<EnumLayout> {
    vec![
        EnumLayout {
            discriminants: vec![0, 7, u32::MAX],
        },
        EnumLayout {
            discriminants: vec![0, 7, u32::MAX],
        },
    ]
}
fn construct(layout: EnumId, discriminant: u32) -> Function {
    Function {
        parameters: vec![],
        result: Type::Enum(layout),
        blocks: vec![block(
            vec![],
            vec![ins(
                0,
                Operation::EnumConstruct {
                    layout,
                    discriminant,
                },
            )],
            Terminator::Return(v(0)),
        )],
    }
}
fn reader(layout: EnumId) -> Function {
    Function {
        parameters: vec![Type::Enum(layout)],
        result: Type::UInt(UInt::U32),
        blocks: vec![block(
            vec![(v(0), Type::Enum(layout))],
            vec![
                ins(1, Operation::Copy(v(0))),
                ins(2, Operation::EnumDiscriminant(v(1))),
            ],
            Terminator::Return(v(2)),
        )],
    }
}
fn selector(layout: EnumId, discriminant: u32, callee: usize) -> Function {
    Function {
        parameters: vec![Type::Bool],
        result: Type::UInt(UInt::U32),
        blocks: vec![
            block(
                vec![(v(0), Type::Bool)],
                vec![
                    ins(
                        1,
                        Operation::EnumConstruct {
                            layout,
                            discriminant,
                        },
                    ),
                    ins(2, Operation::Copy(v(1))),
                ],
                Terminator::Branch {
                    condition: v(0),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![v(2)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![v(1)],
                    },
                },
            ),
            block(
                vec![(v(10), Type::Enum(layout))],
                vec![ins(
                    11,
                    Operation::Call {
                        function: FunctionId(callee),
                        arguments: vec![v(10)],
                    },
                )],
                Terminator::Return(v(11)),
            ),
            block(
                vec![(v(20), Type::Enum(layout))],
                vec![ins(21, Operation::EnumDiscriminant(v(20)))],
                Terminator::Return(v(21)),
            ),
        ],
    }
}
fn scalar() -> Function {
    Function {
        parameters: vec![],
        result: Type::UInt(UInt::U32),
        blocks: vec![block(
            vec![],
            vec![ins(
                0,
                Operation::Literal(Value::UInt {
                    ty: UInt::U32,
                    value: 17,
                }),
            )],
            Terminator::Return(v(0)),
        )],
    }
}
fn unit(
    functions: Vec<Function>,
    exports: Vec<Export>,
    profile: PointerWidth,
    records: Vec<RecordLayout>,
    enums: Vec<EnumLayout>,
) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_layouts(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        profile,
        records,
        enums,
    )
}
fn export(name: &str, function: usize) -> Export {
    Export {
        name: name.into(),
        function: FunctionId(function),
    }
}
fn node(source: &str, checks: &str) {
    let script = format!(
        "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));{checks};console.log('PRIVATE NOMINAL ENUM PASS');"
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
    assert_eq!(result.stdout, b"PRIVATE NOMINAL ENUM PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
#[test]
fn zero_sparse_and_max_tags_keep_nominal_core_identity_and_cross_private_calls() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for discriminant in [0, 7, u32::MAX] {
            let a = EnumId(0);
            let b = EnumId(1);
            let unit = unit(
                vec![
                    selector(a, discriminant, 1),
                    reader(a),
                    selector(b, discriminant, 3),
                    reader(b),
                    construct(a, discriminant),
                    construct(b, discriminant),
                ],
                vec![export("readA", 0), export("readB", 2)],
                profile,
                vec![],
                schemas(),
            )
            .unwrap();
            let va = unit.execute(FunctionId(4), &[], 100).unwrap();
            let vb = unit.execute(FunctionId(5), &[], 100).unwrap();
            assert_eq!(
                va,
                Value::Enum {
                    layout: a,
                    discriminant
                }
            );
            assert_eq!(
                vb,
                Value::Enum {
                    layout: b,
                    discriminant
                }
            );
            assert_ne!(va, vb);
            for function in [0, 2] {
                for flag in [true, false] {
                    assert_eq!(
                        unit.execute(FunctionId(function), &[Value::Bool(flag)], 100)
                            .unwrap(),
                        Value::UInt {
                            ty: UInt::U32,
                            value: u64::from(discriminant)
                        }
                    );
                }
            }
            let module = backend_js::lower_unit(&unit).unwrap();
            node(
                module.source(),
                &format!(
                    "for(const name of ['readA','readB'])for(const flag of [true,false]){{const n=m[name](flag);assert.equal(typeof n,'number');assert.equal(n,{discriminant});}}"
                ),
            );
        }
    }
}
#[test]
fn nominal_mismatches_bad_membership_comparison_and_scalar_casts_are_not_admitted() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let a = EnumId(0);
        let b = EnumId(1);
        // Physically equal tag sets never make distinct Core enum types interchangeable.
        let wrong = unit(
            vec![selector(a, 7, 1), reader(b)],
            vec![export("bad", 0)],
            profile,
            vec![],
            schemas(),
        );
        assert!(wrong.is_err());
        for (layout, tag) in [(a, 8), (EnumId(2), 7)] {
            assert!(
                unit(
                    vec![construct(layout, tag)],
                    vec![export("bad", 0)],
                    profile,
                    vec![],
                    schemas()
                )
                .is_err()
            );
        }
        for operation in [
            Operation::Compare {
                ty: Type::Enum(a),
                op: Comparison::Equal,
                left: v(0),
                right: v(0),
            },
            Operation::Cast {
                value: v(0),
                target: UInt::U32,
            },
        ] {
            let result = if matches!(operation, Operation::Compare { .. }) {
                Type::Bool
            } else {
                Type::UInt(UInt::U32)
            };
            let f = Function {
                parameters: vec![],
                result,
                blocks: vec![block(
                    vec![],
                    vec![
                        ins(
                            0,
                            Operation::EnumConstruct {
                                layout: a,
                                discriminant: 7,
                            },
                        ),
                        ins(1, operation),
                    ],
                    Terminator::Return(v(1)),
                )],
            };
            assert!(unit(vec![f], vec![export("bad", 0)], profile, vec![], schemas()).is_err());
        }
    }
}
#[test]
fn enum_outputs_and_fields_convert_while_public_enum_inputs_remain_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let a = EnumId(0);
        let returned = unit(
            vec![construct(a, 7)],
            vec![export("value", 0)],
            profile,
            vec![],
            schemas(),
        )
        .unwrap();
        node(
            backend_js::lower_unit(&returned).unwrap().source(),
            "assert.equal(m.value(),7);",
        );
        let input = unit(
            vec![reader(a)],
            vec![export("forbidden", 0)],
            profile,
            vec![],
            schemas(),
        )
        .unwrap();
        assert_eq!(
            backend_js::lower_unit(&input).unwrap_err(),
            backend_js::LoweringError::UnsupportedSignature
        );
        let record = RecordLayout {
            fields: vec![RecordField {
                name: "kind".into(),
                ty: Type::Enum(a),
            }],
        };
        let u = unit(
            vec![scalar()],
            vec![export("scalar", 0)],
            profile,
            vec![record],
            schemas(),
        )
        .unwrap();
        node(
            backend_js::lower_unit(&u).unwrap().source(),
            "assert.equal(m.scalar(),17);",
        );
        let u = unit(
            vec![construct(a, 7)],
            vec![export("forbidden", 0)],
            profile,
            vec![],
            schemas(),
        )
        .unwrap();
        assert!(backend_js::lower_scalar_private(&u.functions()[0]).is_err());
    }
}
#[test]
fn unused_enum_layouts_do_not_change_existing_scalar_module_bytes() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let no_enums = unit(
            vec![scalar()],
            vec![export("scalar", 0)],
            profile,
            vec![],
            vec![],
        )
        .unwrap();
        let with_enums = unit(
            vec![scalar()],
            vec![export("scalar", 0)],
            profile,
            vec![],
            schemas(),
        )
        .unwrap();
        let before = backend_js::lower_unit(&no_enums).unwrap();
        let after = backend_js::lower_unit(&with_enums).unwrap();
        assert_eq!(before.source().as_bytes(), after.source().as_bytes());
        node(after.source(), "assert.equal(m.scalar(),17);");
    }
}
