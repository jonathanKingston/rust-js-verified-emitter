use core_ir::*;
fn u() -> Type {
    Type::UInt(UInt::U32)
}
fn r(n: usize) -> Type {
    Type::Record(RecordId(n))
}
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn i(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
pub fn layouts() -> Vec<RecordLayout> {
    let field = |name: &str, ty| RecordField {
        name: name.into(),
        ty,
    };
    vec![
        RecordLayout {
            fields: vec![
                field("before", r(1)),
                field("after", r(1)),
                field("alias", r(1)),
                field("observed", u()),
            ],
        },
        RecordLayout {
            fields: vec![field("count", u()), field("enabled", Type::Bool)],
        },
        RecordLayout { fields: vec![] },
    ]
}
pub fn functions() -> Vec<Function> {
    vec![
        Function {
            parameters: vec![u(), Type::Bool],
            result: r(0),
            blocks: vec![Block {
                parameters: vec![(v(0), u()), (v(1), Type::Bool)],
                instructions: vec![
                    i(
                        2,
                        Operation::Record {
                            record: RecordId(1),
                            fields: vec![v(0), v(1)],
                        },
                    ),
                    i(3, Operation::Copy(v(2))),
                    i(
                        4,
                        Operation::Call {
                            function: FunctionId(1),
                            arguments: vec![v(2)],
                        },
                    ),
                    i(
                        5,
                        Operation::RecordField {
                            record: v(4),
                            field: 0,
                        },
                    ),
                    i(
                        6,
                        Operation::Record {
                            record: RecordId(0),
                            fields: vec![v(2), v(4), v(3), v(5)],
                        },
                    ),
                ],
                terminator: Terminator::Return(v(6)),
            }],
        },
        Function {
            parameters: vec![r(1)],
            result: r(1),
            blocks: vec![Block {
                parameters: vec![(v(0), r(1))],
                instructions: vec![
                    i(
                        1,
                        Operation::RecordField {
                            record: v(0),
                            field: 0,
                        },
                    ),
                    i(
                        2,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 1,
                        }),
                    ),
                    i(
                        3,
                        Operation::Binary {
                            ty: UInt::U32,
                            op: Arithmetic::Add,
                            overflow: Overflow::Checked,
                            left: v(1),
                            right: v(2),
                        },
                    ),
                    i(
                        4,
                        Operation::RecordUpdate {
                            record: v(0),
                            field: 0,
                            value: v(3),
                        },
                    ),
                ],
                terminator: Terminator::Return(v(4)),
            }],
        },
        Function {
            parameters: vec![],
            result: r(2),
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![i(
                    0,
                    Operation::Record {
                        record: RecordId(2),
                        fields: vec![],
                    },
                )],
                terminator: Terminator::Return(v(0)),
            }],
        },
    ]
}
pub fn unit() -> CompilationUnit {
    CompilationUnit::validate_with_records(
        functions(),
        vec![
            Export {
                name: "snapshot".into(),
                function: FunctionId(0),
            },
            Export {
                name: "empty".into(),
                function: FunctionId(2),
            },
        ],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts(),
    )
    .unwrap()
}
