use std::sync::Arc;

use core_ir::*;

const U32: Type = Type::UInt(UInt::U32);
const RECORD: RecordId = RecordId(0);

fn u32v(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

fn some(value: Value) -> Value {
    Value::Option {
        payload: OptionPayload::of(value.ty()).unwrap(),
        value: Some(Arc::new(value)),
    }
}

fn none(payload: OptionPayload) -> Value {
    Value::Option {
        payload,
        value: None,
    }
}

fn layouts() -> Vec<RecordLayout> {
    vec![RecordLayout {
        fields: vec![RecordField {
            name: "count".into(),
            ty: U32,
        }],
    }]
}

fn unit(functions: Vec<Function>) -> Result<CompilationUnit, UnitError> {
    let exports = (0..functions.len())
        .map(|index| Export {
            name: format!("f{index}"),
            function: FunctionId(index),
        })
        .collect();
    CompilationUnit::validate_with_records(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts(),
    )
}

/// `match option { Some(x) => x, None => fallback }`.
fn unwrap_or(payload: Type) -> Function {
    let option = Type::Option(OptionPayload::of(payload).unwrap());
    Function {
        parameters: vec![option, payload],
        result: payload,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), option), (ValueId(1), payload)],
                instructions: vec![],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(0),
                    some: Edge {
                        target: BlockId(1),
                        arguments: vec![],
                    },
                    none: Edge {
                        target: BlockId(2),
                        arguments: vec![ValueId(1)],
                    },
                },
            },
            Block {
                parameters: vec![(ValueId(2), payload)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(2)),
            },
            Block {
                parameters: vec![(ValueId(3), payload)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(3)),
            },
        ],
    }
}

/// `if flag { Some(value) } else { None }`.
fn wrap_if(payload: Type) -> Function {
    let descriptor = OptionPayload::of(payload).unwrap();
    let option = Type::Option(descriptor);
    Function {
        parameters: vec![Type::Bool, payload],
        result: option,
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::Bool), (ValueId(1), payload)],
                instructions: vec![],
                terminator: Terminator::Branch {
                    condition: ValueId(0),
                    yes: Edge {
                        target: BlockId(1),
                        arguments: vec![ValueId(1)],
                    },
                    no: Edge {
                        target: BlockId(2),
                        arguments: vec![],
                    },
                },
            },
            Block {
                parameters: vec![(ValueId(2), payload)],
                instructions: vec![Instruction {
                    result: ValueId(3),
                    operation: Operation::OptionSome(ValueId(2)),
                }],
                terminator: Terminator::Return(ValueId(3)),
            },
            Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(4),
                    operation: Operation::OptionNone(descriptor),
                }],
                terminator: Terminator::Return(ValueId(4)),
            },
        ],
    }
}

fn payloads() -> Vec<(Value, Value)> {
    vec![
        (
            none(OptionPayload::String),
            some(Value::String("fallback".into())),
        ),
        (
            some(Value::String("café 🦀".into())),
            none(OptionPayload::String),
        ),
        (Value::Unit, Value::Unit),
        (Value::Bool(true), Value::Bool(false)),
        (u32v(0), u32v(7)),
        (Value::String("".into()), Value::String("fallback".into())),
        (Value::String("é\0\"".into()), Value::String("x".into())),
        (
            Value::record(RECORD, vec![u32v(3)]),
            Value::record(RECORD, vec![u32v(4)]),
        ),
    ]
}

#[test]
fn match_transfers_each_payload_kind_and_none_takes_the_fallback() {
    for (present, fallback) in payloads() {
        let unit = unit(vec![unwrap_or(present.ty())]).unwrap();
        assert_eq!(
            unit.execute(
                FunctionId(0),
                &[some(present.clone()), fallback.clone()],
                10
            ),
            Ok(present.clone()),
        );
        let absent = none(OptionPayload::of(present.ty()).unwrap());
        assert_eq!(
            unit.execute(FunctionId(0), &[absent, fallback.clone()], 10),
            Ok(fallback),
        );
    }
}

#[test]
fn some_and_none_construct_the_declared_payload_type() {
    for (present, _) in payloads() {
        let unit = unit(vec![wrap_if(present.ty())]).unwrap();
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::Bool(true), present.clone()], 10),
            Ok(some(present.clone())),
        );
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::Bool(false), present.clone()], 10),
            Ok(none(OptionPayload::of(present.ty()).unwrap())),
        );
    }
}

#[test]
fn arguments_check_the_payload_shape_and_range() {
    let unit = unit(vec![unwrap_or(U32)]).unwrap();
    let wrong = Value::Option {
        payload: OptionPayload::UInt(UInt::U32),
        value: Some(Arc::new(Value::Bool(true))),
    };
    assert_eq!(
        unit.execute(FunctionId(0), &[wrong, u32v(1)], 10),
        Err(ExecutionError::ArgumentShape { index: 0 }),
    );
    assert_eq!(
        unit.execute(FunctionId(0), &[none(OptionPayload::Bool), u32v(1)], 10),
        Err(ExecutionError::ArgumentType {
            index: 0,
            expected: Type::Option(OptionPayload::UInt(UInt::U32)),
            actual: Type::Option(OptionPayload::Bool),
        }),
    );
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[some(u32v(u64::from(u32::MAX) + 1)), u32v(1)],
            10
        ),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 }),
    );
}

#[test]
fn validation_refuses_bad_payloads_and_mismatched_successors() {
    // A vector is not an admitted payload.
    let vector = Type::Vector(VectorElement::Bool);
    let mut function = wrap_if(U32);
    function.parameters[1] = vector;
    function.blocks[0].parameters[1].1 = vector;
    function.blocks[1].parameters[0].1 = vector;
    assert_eq!(
        unit(vec![function]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::OptionPayload(ValueId(2)),
        },
    );
    // The Some successor must take the exact payload type first.
    let mut function = unwrap_or(U32);
    function.blocks[1].parameters[0].1 = Type::Bool;
    assert_eq!(
        unit(vec![function]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::OptionalPayloadType {
                target: BlockId(1),
                expected: U32,
                actual: Type::Bool,
            },
        },
    );
    // Unknown nominal payloads refuse.
    let unknown = Type::Option(OptionPayload::Record(RecordId(9)));
    let function = Function {
        parameters: vec![unknown],
        result: Type::Unit,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), unknown)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::Literal(Value::Unit),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    assert_eq!(
        unit(vec![function]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::UnknownRecord(RecordId(9)),
        },
    );
}

#[test]
fn options_are_not_compared_and_borrowed_options_are_not_fields() {
    let ty = Type::Option(OptionPayload::UInt(UInt::U32));
    let function = Function {
        parameters: vec![ty],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::Compare {
                    ty,
                    op: Comparison::Equal,
                    left: ValueId(0),
                    right: ValueId(0),
                },
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    assert_eq!(
        unit(vec![function]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::InvalidComparison,
        },
    );
    let borrowed = RecordLayout {
        fields: vec![RecordField {
            name: "text".into(),
            ty: Type::Option(OptionPayload::Str),
        }],
    };
    assert!(
        CompilationUnit::validate_with_records(
            vec![],
            vec![],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![borrowed],
        )
        .is_err()
    );
}

fn compare(ty: Type, op: Comparison) -> Function {
    Function {
        parameters: vec![ty, ty],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty), (ValueId(1), ty)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::Compare {
                    ty,
                    op,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}

#[test]
fn text_equality_compares_contents_and_refuses_ordering() {
    let equal = unit(vec![
        compare(Type::String, Comparison::Equal),
        compare(Type::String, Comparison::NotEqual),
    ])
    .unwrap();
    let text = |s: &str| Value::String(s.into());
    for (left, right) in [("", ""), ("a", "a"), ("a", "b"), ("é", "e\u{301}")] {
        let same = left == right;
        assert_eq!(
            equal.execute(FunctionId(0), &[text(left), text(right)], 4),
            Ok(Value::Bool(same))
        );
        assert_eq!(
            equal.execute(FunctionId(1), &[text(left), text(right)], 4),
            Ok(Value::Bool(!same))
        );
    }
    assert_eq!(
        unit(vec![compare(Type::String, Comparison::Less)]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::InvalidComparison,
        },
    );
}

fn dispatch() -> Function {
    let word = Type::UInt(UInt::U32);
    Function {
        parameters: vec![Type::Option(OptionPayload::UInt(UInt::U32)), word],
        result: word,
        blocks: vec![
            Block {
                parameters: vec![
                    (ValueId(0), Type::Option(OptionPayload::UInt(UInt::U32))),
                    (ValueId(1), word),
                ],
                instructions: vec![],
                terminator: Terminator::MatchOptionalRecord {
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
    for (editing, expected) in [
        (None, 3),
        (Some(0), 4_294_967_293),
        (Some(u32::MAX), 4_294_967_292),
    ] {
        let editing = editing.map_or_else(
            || none(OptionPayload::UInt(UInt::U32)),
            |value| some(u32v(u64::from(value))),
        );
        assert_eq!(function.execute(&[editing, u32v(3)]), Ok(u32v(expected)));
    }
}

#[test]
fn switch_rejects_wrong_subject_and_payload_types() {
    let mut wrong_subject = dispatch();
    let Terminator::MatchOptionalRecord { option, .. } = &mut wrong_subject.blocks[0].terminator
    else {
        unreachable!();
    };
    *option = ValueId(1);
    assert_eq!(
        wrong_subject.validate(PointerWidth::Bits64).unwrap_err(),
        ValidationError::ExpectedOptionalRecord(ValueId(1))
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

#[test]
fn nested_option_requires_exactly_one_inner_owned_text_option() {
    let inner = Type::Option(OptionPayload::String);
    let unit = unit(vec![unwrap_or(inner)]).unwrap();
    assert_eq!(
        OptionPayload::of(Type::Option(OptionPayload::OptionalString)),
        None
    );
    assert_eq!(OptionPayload::of(Type::Option(OptionPayload::Bool)), None);
    for malformed in [
        Value::String("wrong layer".into()),
        none(OptionPayload::Bool),
        Value::Option {
            payload: OptionPayload::String,
            value: Some(Arc::new(Value::Bool(false))),
        },
    ] {
        let arg = Value::Option {
            payload: OptionPayload::OptionalString,
            value: Some(Arc::new(malformed)),
        };
        assert_eq!(
            unit.execute(FunctionId(0), &[arg, none(OptionPayload::String)], 10),
            Err(ExecutionError::ArgumentShape { index: 0 })
        );
    }
}

#[test]
fn optional_float_preserves_its_core_bits_and_never_uses_a_numeric_sentinel() {
    let unit = unit(vec![unwrap_or(Type::F64)]).unwrap();
    let fallback = Value::F64(0.5f64.to_bits());
    for bits in [
        0,
        1,
        (-0.0f64).to_bits(),
        f64::MAX.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::INFINITY.to_bits(),
        0x7ff8_0000_0000_002a,
    ] {
        let value = Value::F64(bits);
        assert_eq!(
            unit.execute(FunctionId(0), &[some(value.clone()), fallback.clone()], 12),
            Ok(value)
        );
    }
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[none(OptionPayload::F64), fallback.clone()],
            12
        ),
        Ok(fallback.clone())
    );
    let malformed = Value::Option {
        payload: OptionPayload::F64,
        value: Some(Arc::new(Value::Bool(false))),
    };
    assert_eq!(
        unit.execute(FunctionId(0), &[malformed, fallback], 12),
        Err(ExecutionError::ArgumentShape { index: 0 })
    );
}

#[test]
fn discriminant_only_requires_a_scalar_option() {
    let test = |ty| Function {
        parameters: vec![ty],
        result: Type::Bool,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![Instruction {
                result: ValueId(1),
                operation: Operation::ScalarOptionIsSome(ValueId(0)),
            }],
            terminator: Terminator::Return(ValueId(1)),
        }],
    };
    for value in [
        Value::Bool(false),
        Value::I32(i32::MIN),
        u32v(0),
        Value::F64(f64::NAN.to_bits()),
    ] {
        let payload = OptionPayload::of(value.ty()).unwrap();
        let unit = unit(vec![test(Type::Option(payload))]).unwrap();
        assert_eq!(
            unit.execute(FunctionId(0), &[none(payload)], 10),
            Ok(Value::Bool(false))
        );
        assert_eq!(
            unit.execute(FunctionId(0), &[some(value)], 10),
            Ok(Value::Bool(true))
        );
    }
    for ty in [
        U32,
        Type::Option(OptionPayload::String),
        Type::Option(OptionPayload::UInt(UInt::Usize)),
        Type::OptionalRecord(RECORD),
    ] {
        assert_eq!(
            unit(vec![test(ty)]).unwrap_err(),
            UnitError::Function {
                function: FunctionId(0),
                error: ValidationError::OptionPayload(ValueId(0))
            }
        );
    }
}
