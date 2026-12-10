use core_ir::*;
#[path = "support/records.rs"]
mod fixture;
fn n(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
fn validate(
    functions: Vec<Function>,
    layouts: Vec<RecordLayout>,
) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_records(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts,
    )
}
#[test]
fn nested_records_keep_value_snapshots_across_calls_and_update() {
    let unit = fixture::unit();
    for value in [0, 1, 17, 0x80000000, u32::MAX as u64 - 1] {
        for enabled in [false, true] {
            let before = Value::record(RecordId(1), vec![n(value), Value::Bool(enabled)]);
            let after = Value::record(RecordId(1), vec![n(value + 1), Value::Bool(enabled)]);
            let expected = Value::record(
                RecordId(0),
                vec![before.clone(), after, before, n(value + 1)],
            );
            assert_eq!(
                unit.execute(FunctionId(0), &[n(value), Value::Bool(enabled)], 1000),
                Ok(expected)
            );
        }
    }
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[n(u32::MAX as u64), Value::Bool(false)],
            1000
        ),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert_eq!(
        unit.execute(FunctionId(2), &[], 100),
        Ok(Value::record(RecordId(2), vec![]))
    );
    let facts = &unit.functions()[0];
    assert_eq!(
        facts.value_type(BlockId(0), ValueId(4)),
        Some(Type::Record(RecordId(1)))
    );
    assert_eq!(
        facts.value_type(BlockId(0), ValueId(5)),
        Some(Type::UInt(UInt::U32))
    );
    assert_eq!(facts.value_type(BlockId(1), ValueId(4)), None);
    assert_eq!(facts.value_type(BlockId(0), ValueId(999)), None);
}
#[test]
fn record_arguments_validate_nested_shape_nominal_identity_and_range() {
    let unit = fixture::unit();
    for fields in [
        vec![],
        vec![n(1)],
        vec![Value::Bool(true), Value::Bool(false)],
        vec![n(1), n(0)],
    ] {
        assert_eq!(
            unit.execute(FunctionId(1), &[Value::record(RecordId(1), fields)], 100),
            Err(ExecutionError::ArgumentShape { index: 0 })
        );
    }
    assert!(matches!(
        unit.execute(
            FunctionId(1),
            &[Value::record(RecordId(0), vec![n(1), Value::Bool(false)])],
            100
        ),
        Err(ExecutionError::ArgumentType { index: 0, .. })
    ));
    assert_eq!(
        unit.execute(
            FunctionId(1),
            &[Value::record(
                RecordId(1),
                vec![n(4294967296), Value::Bool(false)]
            )],
            100
        ),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    );
}
#[test]
fn layouts_refuse_cycles_duplicate_labels_and_unknown_ids() {
    let mut layouts = fixture::layouts();
    layouts[1].fields[0].ty = Type::Record(RecordId(0));
    assert!(matches!(
        validate(fixture::functions(), layouts),
        Err(UnitError::Records(RecordError::RecursiveLayouts))
    ));
    let mut layouts = fixture::layouts();
    layouts[1].fields[1].name = "count".into();
    assert!(matches!(
        validate(fixture::functions(), layouts),
        Err(UnitError::Records(RecordError::DuplicateField { .. }))
    ));
    let mut layouts = fixture::layouts();
    layouts[0].fields[0].ty = Type::Record(RecordId(999));
    assert!(matches!(
        validate(fixture::functions(), layouts),
        Err(UnitError::Records(RecordError::UnknownRecord(RecordId(
            999
        ))))
    ));
}
#[test]
fn forged_operations_and_unknown_callee_result_layouts_refuse() {
    for mutation in 0..9 {
        let mut f = fixture::functions();
        match mutation {
            0 => {
                f[0].blocks[0].instructions[0].operation = Operation::Record {
                    record: RecordId(1),
                    fields: vec![ValueId(0)],
                }
            }
            1 => {
                f[0].blocks[0].instructions[0].operation = Operation::Record {
                    record: RecordId(1),
                    fields: vec![ValueId(1), ValueId(0)],
                }
            }
            2 => {
                f[0].blocks[0].instructions[3].operation = Operation::RecordField {
                    record: ValueId(4),
                    field: 99,
                }
            }
            3 => {
                f[1].blocks[0].instructions[3].operation = Operation::RecordUpdate {
                    record: ValueId(0),
                    field: 1,
                    value: ValueId(3),
                }
            }
            4 => {
                f[0].blocks[0].instructions[0].operation =
                    Operation::Literal(Value::record(RecordId(1), vec![n(1), Value::Bool(true)]))
            }
            5 => {
                f[0].blocks[0].instructions[3].operation = Operation::Compare {
                    ty: Type::Record(RecordId(1)),
                    op: Comparison::Equal,
                    left: ValueId(2),
                    right: ValueId(4),
                }
            }
            6 => f[1].result = Type::Record(RecordId(999)),
            7 => {
                f[1].blocks[0].instructions[0].operation = Operation::RecordField {
                    record: ValueId(99),
                    field: 0,
                }
            }
            _ => f[0].blocks.push(Block {
                parameters: vec![(ValueId(999), Type::Record(RecordId(999)))],
                instructions: vec![],
                terminator: Terminator::Trap(Trap::Explicit),
            }),
        }
        assert!(
            validate(f, fixture::layouts()).is_err(),
            "accepted mutation {mutation}"
        );
    }
    assert!(
        fixture::functions()
            .remove(0)
            .validate(PointerWidth::Bits64)
            .is_err()
    );
}

#[test]
fn record_value_ranges_use_the_explicit_pointer_profile() {
    let functions = vec![Function {
        parameters: vec![Type::Record(RecordId(0))],
        result: Type::Record(RecordId(0)),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), Type::Record(RecordId(0)))],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    }];
    let layouts = vec![RecordLayout {
        fields: vec![RecordField {
            name: "wide".into(),
            ty: Type::UInt(UInt::Usize),
        }],
    }];
    let exports = vec![Export {
        name: "run".into(),
        function: FunctionId(0),
    }];
    let wide = CompilationUnit::validate_with_records(
        functions.clone(),
        exports.clone(),
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts.clone(),
    )
    .unwrap();
    let narrow = CompilationUnit::validate_with_records(
        functions,
        exports,
        Boundary::CheckedRustScalars,
        PointerWidth::Bits32,
        layouts,
    )
    .unwrap();
    let value = Value::record(
        RecordId(0),
        vec![Value::UInt {
            ty: UInt::Usize,
            value: 1 << 40,
        }],
    );
    assert_eq!(
        wide.execute(FunctionId(0), std::slice::from_ref(&value), 100),
        Ok(value.clone())
    );
    assert_eq!(
        narrow.execute(FunctionId(0), std::slice::from_ref(&value), 100),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    );
}
