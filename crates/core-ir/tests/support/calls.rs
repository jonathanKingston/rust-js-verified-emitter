use core_ir::*;
fn n(i: usize) -> ValueId {
    ValueId(i)
}
fn i(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: n(result),
        operation,
    }
}
fn u() -> Type {
    Type::UInt(UInt::U32)
}
fn literal(result: usize, value: u64) -> Instruction {
    i(
        result,
        Operation::Literal(Value::UInt {
            ty: UInt::U32,
            value,
        }),
    )
}
fn binary(result: usize, op: Arithmetic, left: usize, right: usize) -> Instruction {
    i(
        result,
        Operation::Binary {
            ty: UInt::U32,
            op,
            overflow: Overflow::Checked,
            left: n(left),
            right: n(right),
        },
    )
}
fn call(result: usize, function: usize, arguments: &[usize]) -> Instruction {
    i(
        result,
        Operation::Call {
            function: FunctionId(function),
            arguments: arguments.iter().copied().map(n).collect(),
        },
    )
}
pub fn chain() -> Vec<Function> {
    vec![
        Function {
            parameters: vec![u(), u()],
            result: u(),
            blocks: vec![Block {
                parameters: vec![(n(0), u()), (n(1), u())],
                instructions: vec![call(2, 1, &[1, 0]), call(3, 2, &[2]), call(4, 3, &[3, 2])],
                terminator: Terminator::Return(n(4)),
            }],
        },
        Function {
            parameters: vec![u(), u()],
            result: u(),
            blocks: vec![Block {
                parameters: vec![(n(0), u()), (n(1), u())],
                instructions: vec![binary(2, Arithmetic::Sub, 0, 1)],
                terminator: Terminator::Return(n(2)),
            }],
        },
        Function {
            parameters: vec![u()],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![(n(0), u())],
                instructions: vec![
                    literal(1, 1),
                    binary(2, Arithmetic::Add, 0, 1),
                    i(3, Operation::Literal(Value::Unit)),
                ],
                terminator: Terminator::Return(n(3)),
            }],
        },
        Function {
            parameters: vec![Type::Unit, u()],
            result: u(),
            blocks: vec![Block {
                parameters: vec![(n(0), Type::Unit), (n(1), u())],
                instructions: vec![],
                terminator: Terminator::Return(n(1)),
            }],
        },
    ]
}
pub fn triangular() -> Vec<Function> {
    vec![Function {
        parameters: vec![u()],
        result: u(),
        blocks: vec![
            Block {
                parameters: vec![(n(0), u())],
                instructions: vec![
                    literal(1, 0),
                    i(
                        2,
                        Operation::Compare {
                            ty: u(),
                            op: Comparison::Equal,
                            left: n(0),
                            right: n(1),
                        },
                    ),
                ],
                terminator: Terminator::Branch {
                    condition: n(2),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![n(0)],
                    },
                },
            },
            Block {
                parameters: vec![],
                instructions: vec![literal(3, 0)],
                terminator: Terminator::Return(n(3)),
            },
            Block {
                parameters: vec![(n(4), u())],
                instructions: vec![
                    literal(5, 1),
                    binary(6, Arithmetic::Sub, 4, 5),
                    call(7, 0, &[6]),
                    binary(8, Arithmetic::Add, 7, 4),
                ],
                terminator: Terminator::Return(n(8)),
            },
        ],
    }]
}
pub fn parity() -> Vec<Function> {
    (0..2)
        .map(|which| Function {
            parameters: vec![u()],
            result: Type::Bool,
            blocks: vec![
                Block {
                    parameters: vec![(n(0), u())],
                    instructions: vec![
                        literal(1, 0),
                        i(
                            2,
                            Operation::Compare {
                                ty: u(),
                                op: Comparison::Equal,
                                left: n(0),
                                right: n(1),
                            },
                        ),
                    ],
                    terminator: Terminator::Branch {
                        condition: n(2),
                        yes: Edge {
                            target: BlockId(1),
                            arguments: vec![],
                        },
                        no: Edge {
                            target: BlockId(2),
                            arguments: vec![n(0)],
                        },
                    },
                },
                Block {
                    parameters: vec![],
                    instructions: vec![i(3, Operation::Literal(Value::Bool(which == 0)))],
                    terminator: Terminator::Return(n(3)),
                },
                Block {
                    parameters: vec![(n(4), u())],
                    instructions: vec![
                        literal(5, 1),
                        binary(6, Arithmetic::Sub, 4, 5),
                        call(7, 1 - which, &[6]),
                    ],
                    terminator: Terminator::Return(n(7)),
                },
            ],
        })
        .collect()
}
pub fn endless() -> Vec<Function> {
    vec![Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![call(0, 0, &[])],
            terminator: Terminator::Return(n(0)),
        }],
    }]
}
pub fn usize_call() -> Vec<Function> {
    let t = Type::UInt(UInt::Usize);
    vec![
        Function {
            parameters: vec![t],
            result: t,
            blocks: vec![Block {
                parameters: vec![(n(0), t)],
                instructions: vec![call(1, 1, &[0])],
                terminator: Terminator::Return(n(1)),
            }],
        },
        Function {
            parameters: vec![t],
            result: t,
            blocks: vec![Block {
                parameters: vec![(n(0), t)],
                instructions: vec![],
                terminator: Terminator::Return(n(0)),
            }],
        },
    ]
}
