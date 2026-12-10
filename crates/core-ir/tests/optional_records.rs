use core_ir::*;

const COUNT: Type = Type::UInt(UInt::U32);
const RECORD: RecordId = RecordId(0);
const OTHER: RecordId = RecordId(1);

fn layout(ty: Type) -> RecordLayout {
    RecordLayout {
        fields: vec![RecordField {
            name: "count".into(),
            ty,
        }],
    }
}

fn count(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}

fn flow() -> Function {
    Function {
        parameters: vec![Type::OptionalRecord(RECORD), COUNT],
        result: COUNT,
        blocks: vec![
            Block {
                parameters: vec![
                    (ValueId(0), Type::OptionalRecord(RECORD)),
                    (ValueId(1), COUNT),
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
                parameters: vec![(ValueId(2), Type::Record(RECORD)), (ValueId(3), COUNT)],
                instructions: vec![
                    Instruction {
                        result: ValueId(4),
                        operation: Operation::RecordField {
                            record: ValueId(2),
                            field: 0,
                        },
                    },
                    Instruction {
                        result: ValueId(5),
                        operation: Operation::Binary {
                            ty: UInt::U32,
                            op: Arithmetic::Add,
                            overflow: Overflow::Checked,
                            left: ValueId(4),
                            right: ValueId(3),
                        },
                    },
                ],
                terminator: Terminator::Return(ValueId(5)),
            },
            Block {
                parameters: vec![(ValueId(6), COUNT)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(6)),
            },
        ],
    }
}

fn unit(function: Function) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_records(
        vec![function],
        vec![Export {
            name: "select".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![layout(COUNT), layout(COUNT)],
    )
}

fn some(record: RecordId, payload_record: RecordId, field: Value) -> Value {
    let Value::Record(payload) = Value::record(payload_record, vec![field]) else {
        unreachable!("constructs a record")
    };
    Value::OptionalRecord {
        record,
        payload: Some(payload),
    }
}

#[test]
fn match_binds_nominal_payload_before_explicit_arguments() {
    let unit = unit(flow()).unwrap();
    let none = Value::OptionalRecord {
        record: RECORD,
        payload: None,
    };
    assert_eq!(
        unit.execute(FunctionId(0), &[none, count(7)], 12),
        Ok(count(7))
    );
    let option = some(RECORD, RECORD, count(8));
    assert_eq!(
        unit.execute(FunctionId(0), &[option, count(7)], 12),
        Ok(count(15))
    );
}

#[test]
fn reference_execution_checks_the_exact_nominal_payload_and_its_shape() {
    let unit = unit(flow()).unwrap();
    for forged in [
        some(RECORD, OTHER, count(1)),
        some(RECORD, RECORD, Value::Bool(true)),
    ] {
        assert_eq!(
            unit.execute(FunctionId(0), &[forged, count(3)], 12),
            Err(ExecutionError::ArgumentShape { index: 0 }),
        );
    }
    let oversized = some(RECORD, RECORD, count(u64::from(u32::MAX) + 1));
    assert_eq!(
        unit.execute(FunctionId(0), &[oversized, count(3)], 12),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 }),
    );
}

#[test]
fn validation_refuses_wrong_subject_arity_and_same_shape_payload_type() {
    let mut wrong_type = flow();
    wrong_type.blocks[1].parameters[0].1 = Type::Record(OTHER);
    assert_eq!(
        unit(wrong_type).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::OptionalPayloadType {
                target: BlockId(1),
                expected: Type::Record(RECORD),
                actual: Type::Record(OTHER),
            },
        },
    );
    let mut invalid = flow();
    let Terminator::MatchOptionalRecord { ref mut option, .. } = invalid.blocks[0].terminator
    else {
        unreachable!("fixture starts with a match")
    };
    *option = ValueId(1);
    assert_eq!(
        unit(invalid).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::ExpectedOptionalRecord(ValueId(1)),
        },
    );
    let mut invalid = flow();
    let Terminator::MatchOptionalRecord { ref mut none, .. } = invalid.blocks[0].terminator else {
        unreachable!("fixture starts with a match")
    };
    none.arguments.clear();
    assert_eq!(
        unit(invalid).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::EdgeArity
        },
    );
}

#[test]
fn optional_records_do_not_enter_scalar_comparison() {
    let ty = Type::OptionalRecord(RECORD);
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
        unit(function).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::InvalidComparison
        },
    );
}
