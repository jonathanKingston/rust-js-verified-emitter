//! Handbuilt Core fixtures, not claimed as extracted Rust/LLBC output.
use core_ir::*;
fn t() -> Type {
    Type::UInt(UInt::U32)
}
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn literal(id: usize, value: u64) -> Instruction {
    Instruction {
        result: v(id),
        operation: Operation::Literal(Value::UInt {
            ty: UInt::U32,
            value,
        }),
    }
}
fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(id),
        operation,
    }
}
fn edge(target: usize, arguments: &[usize]) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: arguments.iter().map(|&id| v(id)).collect(),
    }
}
/// mode 0 swaps the two carried operands; modes 1/2 add directly/through a call;
/// mode 3 executes an unused checked addition before doing the swap.
fn looping(mode: usize, result: Type) -> Function {
    let mut exit = vec![];
    let returned = match result {
        Type::Unit => {
            exit.push(instruction(8, Operation::Literal(Value::Unit)));
            8
        }
        Type::Bool => {
            exit.push(instruction(
                8,
                Operation::Compare {
                    ty: t(),
                    op: Comparison::Less,
                    left: v(6),
                    right: v(7),
                },
            ));
            8
        }
        Type::Record(record) => {
            exit.push(instruction(
                8,
                Operation::Record {
                    record,
                    fields: vec![v(6), v(7)],
                },
            ));
            8
        }
        _ => 6,
    };
    let mut step = vec![
        literal(12, 1),
        instruction(
            13,
            Operation::Binary {
                ty: UInt::U32,
                op: Arithmetic::Sub,
                overflow: Overflow::Checked,
                left: v(9),
                right: v(12),
            },
        ),
    ];
    if mode > 0 {
        step.push(instruction(
            14,
            if mode == 2 {
                Operation::Call {
                    function: FunctionId(6),
                    arguments: vec![v(10), v(11)],
                }
            } else {
                Operation::Binary {
                    ty: UInt::U32,
                    op: Arithmetic::Add,
                    overflow: Overflow::Checked,
                    left: v(10),
                    right: v(11),
                }
            },
        ));
    }
    let transfer = if mode == 1 || mode == 2 {
        vec![13, 14, 11]
    } else {
        vec![13, 11, 10]
    };
    Function {
        parameters: vec![t(), t(), t()],
        result,
        blocks: vec![
            Block {
                parameters: vec![(v(0), t()), (v(1), t()), (v(2), t())],
                instructions: vec![
                    literal(3, 0),
                    instruction(
                        4,
                        Operation::Compare {
                            ty: t(),
                            op: Comparison::Equal,
                            left: v(0),
                            right: v(3),
                        },
                    ),
                ],
                terminator: Terminator::Branch {
                    condition: v(4),
                    yes: edge(1, &[1, 2]),
                    no: edge(2, &[0, 1, 2]),
                },
            },
            Block {
                parameters: vec![(v(6), t()), (v(7), t())],
                instructions: exit,
                terminator: Terminator::Return(v(returned)),
            },
            Block {
                parameters: vec![(v(9), t()), (v(10), t()), (v(11), t())],
                instructions: step,
                terminator: Terminator::Jump(edge(0, &transfer)),
            },
        ],
    }
}
fn settle() -> Function {
    Function {
        parameters: vec![Type::Bool],
        result: Type::Bool,
        blocks: vec![
            Block {
                parameters: vec![(v(0), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Jump(edge(1, &[0])),
            },
            Block {
                parameters: vec![(v(1), Type::Bool)],
                instructions: vec![instruction(2, Operation::Literal(Value::Bool(false)))],
                terminator: Terminator::Branch {
                    condition: v(1),
                    yes: edge(1, &[2]),
                    no: edge(2, &[1]),
                },
            },
            Block {
                parameters: vec![(v(3), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Return(v(3)),
            },
        ],
    }
}
pub fn functions() -> Vec<Function> {
    let mut functions = vec![
        looping(0, t()),
        looping(1, t()),
        looping(2, t()),
        looping(3, Type::Unit),
        looping(0, Type::Bool),
        looping(0, Type::Record(RecordId(0))),
        Function {
            parameters: vec![t(), t()],
            result: t(),
            blocks: vec![Block {
                parameters: vec![(v(0), t()), (v(1), t())],
                instructions: vec![instruction(
                    2,
                    Operation::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Add,
                        overflow: Overflow::Checked,
                        left: v(0),
                        right: v(1),
                    },
                )],
                terminator: Terminator::Return(v(2)),
            }],
        },
    ];
    functions.push(settle());
    functions
}
pub fn unit() -> CompilationUnit {
    let mut exports: Vec<_> = [
        "rotate",
        "accumulate",
        "called",
        "ignored",
        "flag",
        "snapshot",
    ]
    .iter()
    .enumerate()
    .map(|(id, name)| Export {
        name: (*name).into(),
        function: FunctionId(id),
    })
    .collect();
    exports.push(Export {
        name: "settle".into(),
        function: FunctionId(7),
    });
    CompilationUnit::validate_with_records(
        functions(),
        exports,
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![
                RecordField {
                    name: "first".into(),
                    ty: t(),
                },
                RecordField {
                    name: "second".into(),
                    ty: t(),
                },
            ],
        }],
    )
    .unwrap()
}
