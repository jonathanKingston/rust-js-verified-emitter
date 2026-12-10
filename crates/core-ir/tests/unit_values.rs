use core_ir::*;
fn id(i: usize) -> ValueId {
    ValueId(i)
}
fn inst(i: usize, operation: Operation) -> Instruction {
    Instruction {
        result: id(i),
        operation,
    }
}
#[test]
fn unit_copy_transfer_and_checked_effects_preserve_types_and_order() {
    let u = Type::UInt(UInt::U32);
    let f = Function {
        parameters: vec![u, Type::Bool],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![(id(0), u), (id(1), Type::Bool)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: id(1),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![id(0)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![],
                    },
                },
            },
            Block {
                parameters: vec![(id(2), u)],
                instructions: vec![
                    inst(
                        3,
                        Operation::Literal(Value::UInt {
                            ty: UInt::U32,
                            value: 1,
                        }),
                    ),
                    inst(
                        4,
                        Operation::Binary {
                            ty: UInt::U32,
                            op: Arithmetic::Add,
                            overflow: Overflow::Checked,
                            left: id(2),
                            right: id(3),
                        },
                    ),
                    inst(5, Operation::Literal(Value::Unit)),
                    inst(6, Operation::Copy(id(5))),
                ],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(3),
                    arguments: vec![id(6)],
                }),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(7, Operation::Literal(Value::Unit))],
                terminator: Terminator::Jump(Edge {
                    target: BlockId(3),
                    arguments: vec![id(7)],
                }),
            },
            Block {
                parameters: vec![(id(8), Type::Unit)],
                instructions: vec![],
                terminator: Terminator::Return(id(8)),
            },
        ],
    }
    .validate(PointerWidth::Bits64)
    .unwrap();
    for b in [false, true] {
        assert_eq!(
            f.execute(&[
                Value::UInt {
                    ty: UInt::U32,
                    value: 0
                },
                Value::Bool(b)
            ]),
            Ok(Value::Unit)
        );
    }
    let max = Value::UInt {
        ty: UInt::U32,
        value: u32::MAX.into(),
    };
    assert_eq!(
        f.execute(&[max.clone(), Value::Bool(false)]),
        Ok(Value::Unit)
    );
    assert_eq!(
        f.execute(&[max.clone(), Value::Bool(true)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert!(matches!(
        f.execute(&[max.clone(), Value::Unit]),
        Err(ExecutionError::ArgumentType { .. })
    ));
    let mut bad = f.ir().clone();
    bad.blocks[3].parameters[0].1 = Type::Bool;
    bad.result = Type::Bool;
    assert!(bad.validate(PointerWidth::Bits64).is_err());
}
#[test]
fn unit_is_not_numeric_boolean_or_ordered() {
    for operation in [
        Operation::Not(id(0)),
        Operation::Cast {
            value: id(0),
            target: UInt::U32,
        },
        Operation::Compare {
            ty: Type::Unit,
            op: Comparison::Less,
            left: id(0),
            right: id(0),
        },
        Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Add,
            overflow: Overflow::Checked,
            left: id(0),
            right: id(0),
        },
    ] {
        let result = match &operation {
            Operation::Cast { .. } | Operation::Binary { .. } => Type::UInt(UInt::U32),
            _ => Type::Bool,
        };
        let f = Function {
            parameters: vec![Type::Unit],
            result,
            blocks: vec![Block {
                parameters: vec![(id(0), Type::Unit)],
                instructions: vec![inst(1, operation)],
                terminator: Terminator::Return(id(1)),
            }],
        };
        assert!(f.validate(PointerWidth::Bits32).is_err());
    }
}
