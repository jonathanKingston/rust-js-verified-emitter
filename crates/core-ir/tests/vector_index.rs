use core_ir::*;

const U32: Type = Type::UInt(UInt::U32);
const USIZE: Type = Type::UInt(UInt::Usize);

fn index(receiver: Type, index: Type, result: Type) -> Function {
    Function {
        parameters: vec![receiver, index],
        result,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), receiver), (ValueId(1), index)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::VectorIndex {
                    vector: ValueId(0),
                    index: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}

#[test]
fn owned_index_returns_exact_element_type_and_traps_at_full_width() {
    let cases = [
        (
            VectorElement::Bool,
            vec![Value::Bool(false), Value::Bool(true), Value::Bool(false)],
        ),
        (
            VectorElement::UInt(UInt::U32),
            [0, 42, u64::from(u32::MAX)]
                .into_iter()
                .map(|value| Value::UInt {
                    ty: UInt::U32,
                    value,
                })
                .collect(),
        ),
        (
            VectorElement::String,
            ["first", "e\u{301}\0🦀", "last"]
                .into_iter()
                .map(|text| Value::String(text.into()))
                .collect(),
        ),
    ];
    let usize_value = |value| Value::UInt {
        ty: UInt::Usize,
        value,
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let maximum = if profile == PointerWidth::Bits32 {
            u64::from(u32::MAX)
        } else {
            u64::MAX
        };
        for (element, entries) in &cases {
            let function = index(Type::Vector(*element), USIZE, element.ty())
                .validate(profile)
                .unwrap();
            let vector = Value::vector(*element, entries.clone());
            for (position, expected) in entries.iter().enumerate() {
                assert_eq!(
                    function.execute(&[vector.clone(), usize_value(position as u64)]),
                    Ok(expected.clone())
                );
            }
            for position in [3, maximum] {
                assert_eq!(
                    function.execute(&[vector.clone(), usize_value(position)]),
                    Err(ExecutionError::Trap(Trap::IndexOutOfBounds)),
                );
            }
            let empty = Value::vector(*element, vec![]);
            assert_eq!(
                function.execute(&[empty, usize_value(0)]),
                Err(ExecutionError::Trap(Trap::IndexOutOfBounds))
            );
        }
    }
}

#[test]
fn index_refuses_wrong_shapes_widths_and_wire_receivers_before_execution() {
    let scalar = VectorElement::UInt(UInt::U32);
    let vector = Type::Vector(scalar);
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let wrong = index(vector, U32, U32);
        assert_eq!(
            wrong.validate(profile).unwrap_err(),
            ValidationError::TypeMismatch {
                value: ValueId(1),
                expected: USIZE,
                actual: U32,
            }
        );
        let wrong_receiver = index(Type::Bool, USIZE, U32);
        assert_eq!(
            wrong_receiver.validate(profile).unwrap_err(),
            ValidationError::ExpectedVector(ValueId(0))
        );
        let function = index(vector, USIZE, U32).validate(profile).unwrap();
        let forged = Value::vector(scalar, vec![Value::Bool(true)]);
        let position = Value::UInt {
            ty: UInt::Usize,
            value: 0,
        };
        assert_eq!(
            function.execute(&[forged, position]),
            Err(ExecutionError::ArgumentShape { index: 0 })
        );

        let record = RecordId(0);
        let unit = CompilationUnit::validate_with_records(
            vec![index(Type::WireVector(record), USIZE, Type::Record(record))],
            vec![Export {
                name: "forged".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![RecordLayout { fields: vec![] }],
        );
        assert_eq!(
            unit.unwrap_err(),
            UnitError::Function {
                function: FunctionId(0),
                error: ValidationError::ExpectedVector(ValueId(0)),
            }
        );
    }
}
