use core_ir::*;
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn t() -> Type {
    Type::UInt(UInt::U8)
}
fn literal(id: usize, n: u64) -> Instruction {
    Instruction {
        result: v(id),
        operation: Operation::Literal(Value::UInt {
            ty: UInt::U8,
            value: n,
        }),
    }
}
fn base() -> Function {
    Function {
        parameters: vec![],
        result: t(),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![literal(0, 42)],
            terminator: Terminator::Return(v(0)),
        }],
    }
}
fn invalid(function: Function) -> ValidationError {
    function.validate(PointerWidth::Bits64).unwrap_err()
}

#[test]
fn validator_rejects_bad_types_ids_profiles_and_signatures() {
    let mut f = base();
    f.blocks.clear();
    assert_eq!(invalid(f), ValidationError::NoEntry);
    let mut f = base();
    f.parameters.push(t());
    assert_eq!(invalid(f), ValidationError::EntrySignature);
    let mut f = base();
    f.blocks[0].instructions.push(literal(0, 1));
    assert_eq!(invalid(f), ValidationError::DuplicateValue(v(0)));
    let mut f = base();
    f.blocks[0].instructions[0].operation = Operation::Copy(v(0));
    assert_eq!(invalid(f), ValidationError::UndefinedValue(v(0)));
    let mut f = base();
    f.blocks[0].instructions[0] = literal(0, 256);
    assert_eq!(invalid(f), ValidationError::LiteralOutOfRange);
    let mut f = base();
    f.result = Type::Bool;
    assert!(matches!(invalid(f), ValidationError::TypeMismatch { .. }));
    let mut f = base();
    f.blocks[0].instructions.push(Instruction {
        result: v(1),
        operation: Operation::Not(v(0)),
    });
    assert!(matches!(invalid(f), ValidationError::TypeMismatch { .. }));
    let mut f = base();
    f.blocks[0].instructions.push(Instruction {
        result: v(1),
        operation: Operation::Binary {
            ty: UInt::U32,
            op: Arithmetic::Add,
            overflow: Overflow::Checked,
            left: v(0),
            right: v(0),
        },
    });
    assert!(matches!(invalid(f), ValidationError::TypeMismatch { .. }));
    let mut f = base();
    f.blocks[0].instructions[0].operation = Operation::Literal(Value::Bool(true));
    f.blocks[0].instructions.push(Instruction {
        result: v(1),
        operation: Operation::Cast {
            value: v(0),
            target: UInt::U32,
        },
    });
    assert_eq!(invalid(f), ValidationError::InvalidCast);
    let mut f = base();
    f.blocks[0].instructions.push(Instruction {
        result: v(1),
        operation: Operation::Compare {
            ty: Type::Bool,
            op: Comparison::Less,
            left: v(0),
            right: v(0),
        },
    });
    assert_eq!(invalid(f), ValidationError::InvalidComparison);
    let f = Function {
        parameters: vec![],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![Instruction {
                result: v(0),
                operation: Operation::Literal(Value::UInt {
                    ty: UInt::Usize,
                    value: 1 << 32,
                }),
            }],
            terminator: Terminator::Return(v(0)),
        }],
    };
    assert_eq!(
        f.clone().validate(PointerWidth::Bits32).unwrap_err(),
        ValidationError::LiteralOutOfRange
    );
    assert!(f.validate(PointerWidth::Bits64).is_ok());
}

#[test]
fn validator_checks_both_edges_and_every_unreachable_block() {
    let edge = |target, args| Edge {
        target: BlockId(target),
        arguments: args,
    };
    let mut f = base();
    f.blocks[0].terminator = Terminator::Jump(edge(9, vec![]));
    assert_eq!(invalid(f), ValidationError::UnknownBlock(BlockId(9)));
    let mut f = base();
    f.blocks[0].terminator = Terminator::Jump(edge(0, vec![]));
    assert!(f.validate(PointerWidth::Bits64).is_ok());
    let mut f = base();
    f.blocks.push(Block {
        parameters: vec![(v(1), t())],
        instructions: vec![],
        terminator: Terminator::Return(v(1)),
    });
    f.blocks[0].terminator = Terminator::Jump(edge(1, vec![]));
    assert_eq!(invalid(f.clone()), ValidationError::EdgeArity);
    f.blocks[0].terminator = Terminator::Jump(edge(1, vec![v(0)]));
    f.blocks[1].terminator = Terminator::Return(v(0));
    assert_eq!(invalid(f.clone()), ValidationError::UndefinedValue(v(0)));
    f.blocks[1].terminator = Terminator::Return(v(1));
    f.blocks[1].parameters[0].1 = Type::Bool;
    assert!(matches!(invalid(f), ValidationError::TypeMismatch { .. }));
    let mut f = base();
    f.blocks.push(Block {
        parameters: vec![],
        instructions: vec![literal(1, 999)],
        terminator: Terminator::Return(v(1)),
    });
    assert_eq!(invalid(f), ValidationError::LiteralOutOfRange);
    let mut f = base();
    f.blocks.push(Block {
        parameters: vec![(v(0), t())],
        instructions: vec![],
        terminator: Terminator::Return(v(0)),
    });
    assert_eq!(invalid(f), ValidationError::DuplicateValue(v(0)));
    let mut f = base();
    f.blocks[0].terminator = Terminator::Branch {
        condition: v(0),
        yes: edge(1, vec![]),
        no: edge(1, vec![]),
    };
    assert!(matches!(invalid(f), ValidationError::TypeMismatch { .. }));
    let mut f = base();
    f.blocks[0].instructions.push(Instruction {
        result: v(1),
        operation: Operation::Literal(Value::Bool(true)),
    });
    f.blocks.push(Block {
        parameters: vec![],
        instructions: vec![literal(2, 1)],
        terminator: Terminator::Return(v(2)),
    });
    f.blocks[0].terminator = Terminator::Branch {
        condition: v(1),
        yes: edge(1, vec![]),
        no: edge(42, vec![]),
    };
    assert_eq!(invalid(f), ValidationError::UnknownBlock(BlockId(42)));
}

#[test]
fn selected_branch_only_executes_and_block_arguments_are_parallel() {
    let f = Function {
        parameters: vec![Type::Bool, t(), t()],
        result: t(),
        blocks: vec![
            Block {
                parameters: vec![(v(0), Type::Bool), (v(1), t()), (v(2), t())],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: v(0),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![v(2), v(1)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![],
                    },
                },
            },
            Block {
                parameters: vec![(v(3), t()), (v(4), t())],
                instructions: vec![Instruction {
                    result: v(5),
                    operation: Operation::Binary {
                        ty: UInt::U8,
                        op: Arithmetic::Sub,
                        overflow: Overflow::Checked,
                        left: v(3),
                        right: v(4),
                    },
                }],
                terminator: Terminator::Return(v(5)),
            },
            Block {
                parameters: vec![],
                instructions: vec![],
                terminator: Terminator::Trap(Trap::Explicit),
            },
        ],
    }
    .validate(PointerWidth::Bits64)
    .unwrap();
    let int = |n| Value::UInt {
        ty: UInt::U8,
        value: n,
    };
    assert_eq!(f.execute(&[Value::Bool(true), int(2), int(9)]), Ok(int(7)));
    assert_eq!(
        f.execute(&[Value::Bool(false), int(2), int(9)]),
        Err(ExecutionError::Trap(Trap::Explicit))
    );
}

#[test]
fn instruction_order_preserves_the_first_trap() {
    for division_first in [false, true] {
        let mut f = base();
        f.blocks[0].instructions = vec![literal(0, 255), literal(1, 1), literal(2, 0)];
        let add = Operation::Binary {
            ty: UInt::U8,
            op: Arithmetic::Add,
            overflow: Overflow::Checked,
            left: v(0),
            right: v(1),
        };
        let div = Operation::Binary {
            ty: UInt::U8,
            op: Arithmetic::Div,
            overflow: Overflow::Checked,
            left: v(1),
            right: v(2),
        };
        let (a, b) = if division_first {
            (div, add)
        } else {
            (add, div)
        };
        f.blocks[0].instructions.extend([
            Instruction {
                result: v(3),
                operation: a,
            },
            Instruction {
                result: v(4),
                operation: b,
            },
        ]);
        f.blocks[0].terminator = Terminator::Return(v(4));
        assert_eq!(
            f.validate(PointerWidth::Bits64).unwrap().execute(&[]),
            Err(ExecutionError::Trap(if division_first {
                Trap::DivisionByZero
            } else {
                Trap::Overflow
            }))
        );
    }
}

#[test]
fn interpreter_checks_foreign_arguments_before_any_execution() {
    let f = Function {
        parameters: vec![t()],
        result: t(),
        blocks: vec![Block {
            parameters: vec![(v(0), t())],
            instructions: vec![],
            terminator: Terminator::Trap(Trap::Explicit),
        }],
    }
    .validate(PointerWidth::Bits32)
    .unwrap();
    assert_eq!(f.profile(), PointerWidth::Bits32);
    let usize32 = Function {
        parameters: vec![Type::UInt(UInt::Usize)],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![(v(0), Type::UInt(UInt::Usize))],
            instructions: vec![],
            terminator: Terminator::Return(v(0)),
        }],
    }
    .validate(PointerWidth::Bits32)
    .unwrap();
    assert_eq!(
        usize32.execute(&[Value::UInt {
            ty: UInt::Usize,
            value: 1 << 32
        }]),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    );

    assert_eq!(f.execute(&[]), Err(ExecutionError::ArgumentCount));
    assert!(matches!(
        f.execute(&[Value::Bool(true)]),
        Err(ExecutionError::ArgumentType { index: 0, .. })
    ));
    assert_eq!(
        f.execute(&[Value::UInt {
            ty: UInt::U8,
            value: 256
        }]),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    );
    assert_eq!(
        f.execute(&[Value::UInt {
            ty: UInt::U8,
            value: 1
        }]),
        Err(ExecutionError::Trap(Trap::Explicit))
    );
}

#[path = "support/cycles.rs"]
mod cycles;
#[test]
fn cyclic_edges_keep_types_parallel_values_calls_and_first_traps() {
    let unit = cycles::unit();
    let int = |value| Value::UInt {
        ty: UInt::U32,
        value,
    };
    for n in [0, 1, 2, 3, 16, 33] {
        let input = [int(n), int(7), int(9)];
        assert_eq!(
            unit.execute(FunctionId(0), &input, 1000),
            Ok(int(if n % 2 == 0 { 7 } else { 9 }))
        );
        for function in [1, 2] {
            assert_eq!(
                unit.execute(FunctionId(function), &input, 1000),
                Ok(int(7 + n * 9))
            );
        }
        assert_eq!(unit.execute(FunctionId(3), &input, 1000), Ok(Value::Unit));
        assert_eq!(
            unit.execute(FunctionId(4), &input, 1000),
            Ok(Value::Bool(n % 2 == 0))
        );
    }
    for function in [1, 2, 3] {
        assert_eq!(
            unit.execute(
                FunctionId(function),
                &[int(1), int(u32::MAX.into()), int(1)],
                100
            ),
            Err(ExecutionError::Trap(Trap::Overflow))
        );
        assert!(
            unit.execute(
                FunctionId(function),
                &[int(0), int(u32::MAX.into()), int(1)],
                100
            )
            .is_ok()
        );
    }
    let mut endless = base();
    endless.blocks[0].instructions.clear();
    endless.blocks[0].terminator = Terminator::Jump(Edge {
        target: BlockId(0),
        arguments: vec![],
    });
    let endless = endless.validate(PointerWidth::Bits64).unwrap();
    assert_eq!(
        endless.execute_with_fuel(&[], 100),
        Err(ExecutionError::StepLimit)
    );
    assert_eq!(
        unit.execute(FunctionId(0), &[int(1), int(2), int(3)], 0),
        Err(ExecutionError::StepLimit)
    );
    // Removing the old forward-edge restriction must not remove edge checking.
    let mut invalid_loop = cycles::functions().remove(0);
    let Terminator::Jump(edge) = &mut invalid_loop.blocks[2].terminator else {
        unreachable!()
    };
    edge.arguments.pop();
    assert_eq!(invalid(invalid_loop), ValidationError::EdgeArity);
    let mut invalid_loop = cycles::functions().remove(0);
    invalid_loop.blocks[2].parameters[1].1 = Type::Bool;
    assert!(matches!(
        invalid(invalid_loop),
        ValidationError::TypeMismatch { .. }
    ));
}
