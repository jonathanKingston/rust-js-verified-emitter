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
