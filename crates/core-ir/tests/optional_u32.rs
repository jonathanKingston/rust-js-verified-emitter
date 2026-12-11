use core_ir::*;

fn validate_option(payload: Value, constructor: Operation) -> Result<CompilationUnit, UnitError> {
    let function = Function {
        parameters: vec![],
        result: Type::OptionalU32,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(payload),
                },
                Instruction {
                    result: ValueId(1),
                    operation: constructor,
                },
            ],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    CompilationUnit::validate(
        vec![function],
        vec![Export {
            name: "optional".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
}

#[test]
fn some_requires_an_already_validated_u32_operand() {
    for payload in [
        Value::Bool(false),
        Value::UInt {
            ty: UInt::U8,
            value: 0,
        },
    ] {
        let actual = payload.ty();
        assert_eq!(
            validate_option(payload, Operation::OptionalU32Some(ValueId(0))).unwrap_err(),
            UnitError::Function {
                function: FunctionId(0),
                error: ValidationError::TypeMismatch {
                    value: ValueId(0),
                    expected: Type::UInt(UInt::U32),
                    actual,
                },
            },
        );
    }
    for payload in [
        Value::UInt {
            ty: UInt::U32,
            value: u64::from(u32::MAX) + 1,
        },
        Value::OptionalU32(None),
        Value::OptionalU32(Some(0)),
    ] {
        assert_eq!(
            validate_option(payload, Operation::OptionalU32Some(ValueId(0))).unwrap_err(),
            UnitError::Function {
                function: FunctionId(0),
                error: ValidationError::LiteralOutOfRange
            },
        );
    }
}

#[test]
fn option_values_do_not_enter_scalar_comparison() {
    assert_eq!(
        validate_option(
            Value::Bool(true),
            Operation::Compare {
                ty: Type::OptionalU32,
                op: Comparison::Equal,
                left: ValueId(0),
                right: ValueId(0),
            }
        )
        .unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::InvalidComparison
        },
    );
}

fn dispatch() -> Function {
    let word = Type::UInt(UInt::U32);
    Function {
        parameters: vec![Type::OptionalU32, word],
        result: word,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::OptionalU32), (ValueId(1), word)],
                instructions: vec![],
                terminator: Terminator::MatchOptionalU32 {
                    option: ValueId(0),
                    some: Edge {
                        target: BlockId(1),
                        arguments: vec![ValueId(1)],
                    },
                    none: Edge {
                        target: BlockId(2),
                        arguments: vec![ValueId(1)],
                    },
                },
            },
            Block {
                parameters: vec![(ValueId(2), word), (ValueId(3), word)],
                instructions: vec![Instruction {
                    result: ValueId(4),
                    operation: Operation::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Sub,
                        overflow: Overflow::Wrapping,
                        left: ValueId(2),
                        right: ValueId(3),
                    },
                }],
                terminator: Terminator::Return(ValueId(4)),
            },
            Block {
                parameters: vec![(ValueId(5), word)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(5)),
            },
        ],
    }
}

#[test]
fn switch_selects_tag_and_places_payload_before_explicit_arguments() {
    let function = dispatch().validate(PointerWidth::Bits64).unwrap();
    let u32_value = |value| Value::UInt {
        ty: UInt::U32,
        value,
    };
    for (editing, expected) in [
        (None, 3),
        (Some(0), 4_294_967_293),
        (Some(u32::MAX), 4_294_967_292),
    ] {
        assert_eq!(
            function.execute(&[Value::OptionalU32(editing), u32_value(3)]),
            Ok(u32_value(expected))
        );
    }
}

#[test]
fn switch_rejects_wrong_subject_and_payload_types() {
    let mut wrong_subject = dispatch();
    let Terminator::MatchOptionalU32 { option, .. } = &mut wrong_subject.blocks[0].terminator
    else {
        unreachable!();
    };
    *option = ValueId(1);
    assert_eq!(
        wrong_subject.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::TypeMismatch {
            value: ValueId(1),
            expected: Type::OptionalU32,
            actual: Type::UInt(UInt::U32),
        }
    );

    let mut wrong_payload = dispatch();
    wrong_payload.blocks[1].parameters[0].1 = Type::Bool;
    assert_eq!(
        wrong_payload.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::OptionalPayloadType {
            target: BlockId(1),
            expected: Type::UInt(UInt::U32),
            actual: Type::Bool,
        }
    );
}
