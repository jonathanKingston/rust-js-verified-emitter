use core_ir::*;
fn length(element: VectorElement, profile: PointerWidth) -> ValidatedFunction {
    Function {
        parameters: vec![Type::Vector(element)],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Vector(element))],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::VectorLength(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    }
    .validate(profile)
    .unwrap()
}
#[test]
fn lengths_preserve_tags_profiles_and_payload_validation() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for count in [0, 1, 3, 255] {
            let vector = Value::vector(
                VectorElement::UInt(UInt::U32),
                vec![
                    Value::UInt {
                        ty: UInt::U32,
                        value: 7
                    };
                    count
                ],
            );
            assert_eq!(
                length(VectorElement::UInt(UInt::U32), profile).execute(&[vector]),
                Ok(Value::UInt {
                    ty: UInt::Usize,
                    value: count as u64
                })
            );
        }
        let f = length(VectorElement::Bool, profile);
        assert!(
            f.execute(&[Value::vector(
                VectorElement::Bool,
                vec![Value::UInt {
                    ty: UInt::U32,
                    value: 1
                }]
            )])
            .is_err()
        );
        assert!(
            f.execute(&[Value::vector(VectorElement::String, vec![])])
                .is_err()
        );
    }
}
#[test]
fn wrong_operand_is_refused_even_in_dead_blocks() {
    let f = Function {
        parameters: vec![],
        result: Type::Bool,
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Bool(true)),
                }],
                terminator: Terminator::Return(ValueId(0)),
            },
            Block {
                parameters: vec![(ValueId(1), Type::Bool)],
                instructions: vec![Instruction {
                    result: ValueId(2),
                    operation: Operation::VectorLength(ValueId(1)),
                }],
                terminator: Terminator::Return(ValueId(1)),
            },
        ],
    };
    assert_eq!(
        f.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::ExpectedVector(ValueId(1))
    );
}

#[test]
fn nominal_record_vector_length_does_not_read_or_copy_fields() {
    let record = RecordId(0);
    let element = VectorElement::Record(record);
    let vector = Type::Vector(element);
    let f = Function {
        parameters: vec![vector],
        result: Type::UInt(UInt::Usize),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), vector)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::VectorLength(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = CompilationUnit::validate_with_records(
            vec![f.clone()],
            vec![Export {
                name: "reference_only".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![RecordLayout {
                fields: vec![RecordField {
                    name: "id".into(),
                    ty: Type::UInt(UInt::U32),
                }],
            }],
        )
        .unwrap();
        let rows = Value::vector(
            element,
            vec![
                Value::record(
                    record,
                    vec![Value::UInt {
                        ty: UInt::U32,
                        value: 7
                    }]
                );
                3
            ],
        );
        assert_eq!(
            unit.execute(FunctionId(0), &[rows], 20),
            Ok(Value::UInt {
                ty: UInt::Usize,
                value: 3
            })
        );
        let bad = Value::vector(
            element,
            vec![Value::record(record, vec![Value::Bool(true)])],
        );
        assert!(unit.execute(FunctionId(0), &[bad], 20).is_err());
    }
}
