//! Immutable Core arrays do not imply JavaScript or public-array ABI admission.
use core_ir::*;
fn unit(function: Function) -> CompilationUnit {
    CompilationUnit::validate(
        vec![function],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
    .unwrap()
}
#[test]
fn public_array_signatures_refuse_but_private_arrays_are_admitted() {
    let ty = Type::Array {
        element: UInt::U32,
        length: 1,
    };
    let raw = Function {
        parameters: vec![ty],
        result: ty,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let array_unit = unit(raw);
    assert!(matches!(
        backend_js::lower_unit(&array_unit),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
    assert!(backend_js::lower_scalar_private(&array_unit.functions()[0]).is_ok());
    assert!(backend_js::lower_checked_u32_add(&array_unit.functions()[0], "run").is_err());
    for dead in [false, true] {
        let array = Instruction {
            result: ValueId(1),
            operation: Operation::Array {
                element: UInt::U32,
                values: vec![],
            },
        };
        let first = Block {
            parameters: vec![],
            instructions: vec![Instruction {
                result: ValueId(0),
                operation: Operation::Literal(Value::Unit),
            }],
            terminator: Terminator::Return(ValueId(0)),
        };
        let mut blocks = vec![first];
        if dead {
            blocks.push(Block {
                parameters: vec![],
                instructions: vec![array],
                terminator: Terminator::Trap(Trap::Explicit),
            });
        } else {
            blocks[0].instructions.push(array);
        }
        let array_unit = unit(Function {
            parameters: vec![],
            result: Type::Unit,
            blocks,
        });
        assert!(backend_js::lower_unit(&array_unit).is_ok());
    }
    for operation in [
        Operation::ArrayLength(ValueId(0)),
        Operation::ArrayGet {
            array: ValueId(0),
            index: ValueId(1),
        },
        Operation::ArraySetCopy {
            array: ValueId(0),
            index: ValueId(1),
            value: ValueId(2),
        },
    ] {
        let raw = Function {
            parameters: vec![ty, Type::UInt(UInt::Usize), Type::UInt(UInt::U32)],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![
                    (ValueId(0), ty),
                    (ValueId(1), Type::UInt(UInt::Usize)),
                    (ValueId(2), Type::UInt(UInt::U32)),
                ],
                instructions: vec![
                    Instruction {
                        result: ValueId(3),
                        operation,
                    },
                    Instruction {
                        result: ValueId(4),
                        operation: Operation::Literal(Value::Unit),
                    },
                ],
                terminator: Terminator::Return(ValueId(4)),
            }],
        };
        assert!(matches!(
            backend_js::lower_unit(&unit(raw)),
            Err(backend_js::LoweringError::UnsupportedSignature)
        ));
    }
}
#[test]
fn array_bounds_trap_is_not_silently_mapped_to_javascript() {
    let raw = Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![],
            terminator: Terminator::Trap(Trap::IndexOutOfBounds),
        }],
    };
    assert!(matches!(
        backend_js::lower_unit(&unit(raw)),
        Err(backend_js::LoweringError::UnsupportedControlFlow)
    ));
}

#[test]
fn oversized_arrays_refuse_in_signatures_dead_blocks_and_length_operands() {
    let huge = Type::Array {
        element: UInt::U8,
        length: u64::from(u32::MAX) + 1,
    };
    let raw = Function {
        parameters: vec![huge],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), huge)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::ArrayLength(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    let validated = raw.validate(PointerWidth::Bits64).unwrap();
    assert!(matches!(
        backend_js::lower_scalar_private(&validated),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
    let raw = Function {
        parameters: vec![],
        result: Type::Unit,
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(0)),
            },
            Block {
                parameters: vec![(ValueId(1), huge)],
                instructions: vec![Instruction {
                    result: ValueId(2),
                    operation: Operation::ArrayLength(ValueId(1)),
                }],
                terminator: Terminator::Trap(Trap::Explicit),
            },
        ],
    };
    assert!(matches!(
        backend_js::lower_unit(&unit(raw)),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
    let raw = Function {
        parameters: vec![],
        result: huge,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![],
            terminator: Terminator::Trap(Trap::Explicit),
        }],
    };
    assert!(matches!(
        backend_js::lower_scalar_private(&raw.validate(PointerWidth::Bits64).unwrap()),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
}
