use core_ir::*;

fn block(result: ValueId, instructions: Vec<Instruction>) -> Block {
    Block {
        parameters: vec![],
        instructions,
        terminator: Terminator::Return(result),
    }
}

#[test]
fn validates_the_element_tag_even_for_empty_and_unused_vectors() {
    let element = VectorElement::UInt(UInt::Usize);
    let constructor = Function {
        parameters: vec![],
        result: Type::Vector(element),
        blocks: vec![block(
            ValueId(0),
            vec![Instruction {
                result: ValueId(0),
                operation: Operation::VectorEmpty(element),
            }],
        )],
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let checked = constructor.clone().validate(profile).unwrap();
        assert_eq!(checked.execute(&[]), Ok(Value::vector(element, vec![])));
    }
    let mut bad = constructor;
    bad.result = Type::Bool;
    bad.blocks[0].instructions[0].operation =
        Operation::VectorEmpty(VectorElement::Record(RecordId(8)));
    bad.blocks[0].instructions.push(Instruction {
        result: ValueId(1),
        operation: Operation::Literal(Value::Bool(true)),
    });
    bad.blocks[0].terminator = Terminator::Return(ValueId(1));
    assert_eq!(
        bad.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::UnknownRecord(RecordId(8))
    );
}

fn identity(element: VectorElement, profile: PointerWidth) -> ValidatedFunction {
    let vector = Type::Vector(element);
    Function {
        parameters: vec![vector],
        result: vector,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), vector)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    }
    .validate(profile)
    .unwrap()
}

#[test]
fn interpreter_checks_every_vector_payload_under_the_explicit_profile() {
    let string = identity(VectorElement::String, PointerWidth::Bits64);
    assert!(matches!(
        string.execute(&[Value::vector(
            VectorElement::String,
            vec![Value::Str("same contents".into())]
        )]),
        Err(ExecutionError::ArgumentShape { index: 0 })
    ));
    assert!(matches!(
        string.execute(&[Value::vector(VectorElement::Bool, vec![])]),
        Err(ExecutionError::ArgumentType { index: 0, .. })
    ));
    let element = VectorElement::UInt(UInt::Usize);
    let value = Value::vector(
        element,
        vec![Value::UInt {
            ty: UInt::Usize,
            value: u64::MAX,
        }],
    );
    assert!(
        identity(element, PointerWidth::Bits32)
            .execute(std::slice::from_ref(&value))
            .is_err()
    );
    assert_eq!(
        identity(element, PointerWidth::Bits64).execute(std::slice::from_ref(&value)),
        Ok(value)
    );
}
