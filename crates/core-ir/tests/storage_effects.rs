//! Handbuilt Core IR: source frontends and JS storage admission remain separate.
use core_ir::*;
fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn reference(access: RecordAccess) -> Type {
    Type::RecordRef {
        record: RecordId(0),
        access,
    }
}
fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn function(
    parameters: Vec<Type>,
    result: Type,
    instructions: Vec<Instruction>,
    terminator: Terminator,
) -> Function {
    Function {
        blocks: vec![Block {
            parameters: parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(i, t)| (ValueId(i), t))
                .collect(),
            instructions,
            terminator,
        }],
        parameters,
        result,
    }
}
fn layouts() -> Vec<RecordLayout> {
    vec![RecordLayout {
        fields: vec![RecordField {
            name: "left".into(),
            ty: Type::UInt(UInt::U32),
        }],
    }]
}
fn validate(functions: Vec<Function>) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_records(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        layouts(),
    )
}
fn ordered(before: bool) -> CompilationUnit {
    let write = instruction(
        3,
        Operation::RecordWrite {
            record: ValueId(0),
            field: 0,
            value: ValueId(2),
        },
    );
    let call = instruction(
        4,
        Operation::Call {
            function: FunctionId(1),
            arguments: vec![ValueId(1)],
        },
    );
    let mut instructions = vec![instruction(2, Operation::Literal(word(7)))];
    if before {
        instructions.extend([write, call]);
    } else {
        instructions.extend([call, write]);
    }
    instructions.push(instruction(
        5,
        Operation::RecordRead {
            record: ValueId(0),
            field: 0,
        },
    ));
    let rw = reference(RecordAccess::ReadWrite);
    validate(vec![
        function(
            vec![rw, rw],
            Type::UInt(UInt::U32),
            instructions,
            Terminator::Return(ValueId(5)),
        ),
        function(
            vec![rw],
            Type::Unit,
            vec![
                instruction(
                    1,
                    Operation::RecordRead {
                        record: ValueId(0),
                        field: 0,
                    },
                ),
                instruction(2, Operation::Literal(word(1))),
                instruction(
                    3,
                    Operation::Binary {
                        ty: UInt::U32,
                        op: Arithmetic::Add,
                        overflow: Overflow::Checked,
                        left: ValueId(1),
                        right: ValueId(2),
                    },
                ),
                instruction(
                    4,
                    Operation::RecordWrite {
                        record: ValueId(0),
                        field: 0,
                        value: ValueId(3),
                    },
                ),
            ],
            Terminator::Return(ValueId(4)),
        ),
    ])
    .unwrap()
}
#[test]
fn calls_share_ordered_storage_and_failure_keeps_prior_writes() {
    for before in [false, true] {
        for second_value in [0, 4, u32::MAX - 1, u32::MAX] {
            let unit = ordered(before);
            let mut storage = unit.record_storage();
            let first = storage
                .allocate(RecordId(0), vec![word(31)], RecordAccess::ReadWrite)
                .unwrap();
            let second = storage
                .allocate(
                    RecordId(0),
                    vec![word(second_value)],
                    RecordAccess::ReadWrite,
                )
                .unwrap();
            let args = [
                Value::RecordRef(first.clone()),
                Value::RecordRef(second.clone()),
            ];
            let result = unit.execute_in_storage(FunctionId(0), &args, 100, &mut storage);
            if second_value == u32::MAX {
                assert_eq!(result, Err(ExecutionError::Trap(Trap::Overflow)));
                assert_eq!(
                    storage.read_scalar(&first, 0).unwrap(),
                    word(if before { 7 } else { 31 })
                );
                assert_eq!(storage.read_scalar(&second, 0).unwrap(), word(u32::MAX));
            } else {
                assert_eq!(result, Ok(word(7)));
                assert_eq!(storage.read_scalar(&first, 0).unwrap(), word(7));
                assert_eq!(
                    storage.read_scalar(&second, 0).unwrap(),
                    word(second_value + 1)
                );
            }
        }
    }
}
#[test]
fn reference_aliases_and_budget_errors_keep_executed_effects() {
    let unit = ordered(true);
    let mut storage = unit.record_storage();
    let same = storage
        .allocate(RecordId(0), vec![word(31)], RecordAccess::ReadWrite)
        .unwrap();
    let args = [
        Value::RecordRef(same.clone()),
        Value::RecordRef(same.clone()),
    ];
    // Internal capability semantics allow aliases; this is not valid native &mut parity.
    assert_eq!(
        unit.execute_in_storage(FunctionId(0), &args, 100, &mut storage),
        Ok(word(8))
    );
    assert_eq!(storage.read_scalar(&same, 0).unwrap(), word(8));
    assert_eq!(
        unit.execute_in_storage(FunctionId(0), &args, 2, &mut storage),
        Err(ExecutionError::StepLimit)
    );
    assert_eq!(storage.read_scalar(&same, 0).unwrap(), word(7));
}
#[test]
fn store_and_handle_contexts_are_checked_before_source_effects() {
    let unit = ordered(true);
    let mut storage = unit.record_storage();
    let mut foreign = unit.record_storage();
    let first = storage
        .allocate(RecordId(0), vec![word(31)], RecordAccess::ReadWrite)
        .unwrap();
    let other = foreign
        .allocate(RecordId(0), vec![word(4)], RecordAccess::ReadWrite)
        .unwrap();
    assert_eq!(
        unit.execute_in_storage(
            FunctionId(0),
            &[Value::RecordRef(first.clone()), Value::RecordRef(other)],
            100,
            &mut storage
        ),
        Err(ExecutionError::Storage(StorageError::ForeignHandle))
    );
    assert_eq!(storage.read_scalar(&first, 0).unwrap(), word(31));
    let different_unit = ordered(true);
    assert_eq!(
        different_unit.execute_in_storage(FunctionId(0), &[], 100, &mut storage),
        Err(ExecutionError::StorageContextMismatch)
    );
}
#[test]
fn allocation_share_snapshot_and_literal_refusal_are_explicit() {
    let unit = validate(vec![function(
        vec![Type::UInt(UInt::U32)],
        Type::Record(RecordId(0)),
        vec![
            instruction(
                1,
                Operation::Record {
                    record: RecordId(0),
                    fields: vec![ValueId(0)],
                },
            ),
            instruction(
                2,
                Operation::RecordAllocate {
                    value: ValueId(1),
                    access: RecordAccess::ReadWrite,
                },
            ),
            instruction(3, Operation::RecordShare(ValueId(2))),
            instruction(4, Operation::RecordSnapshot(ValueId(3))),
        ],
        Terminator::Return(ValueId(4)),
    )])
    .unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[word(9)], 100),
        Ok(Value::record(RecordId(0), vec![word(9)]))
    );
    assert_eq!(
        unit.functions()[0].value_type(BlockId(0), ValueId(3)),
        Some(reference(RecordAccess::ReadOnly))
    );
    let mut storage = unit.record_storage();
    let handle = storage
        .allocate(RecordId(0), vec![word(1)], RecordAccess::ReadWrite)
        .unwrap();
    let error = validate(vec![function(
        vec![],
        reference(RecordAccess::ReadWrite),
        vec![instruction(0, Operation::Literal(Value::RecordRef(handle)))],
        Terminator::Return(ValueId(0)),
    )])
    .unwrap_err();
    assert_eq!(
        error,
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::LiteralOutOfRange
        }
    );
}
#[test]
fn validator_rejects_weakening_escapes_and_unreachable_writes() {
    let ro = reference(RecordAccess::ReadOnly);
    let invalid = function(
        vec![ro],
        Type::Unit,
        vec![
            instruction(1, Operation::Literal(word(9))),
            instruction(
                2,
                Operation::RecordWrite {
                    record: ValueId(0),
                    field: 0,
                    value: ValueId(1),
                },
            ),
        ],
        Terminator::Return(ValueId(2)),
    );
    assert_eq!(
        validate(vec![invalid.clone()]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::ReadOnlyReference(ValueId(0))
        }
    );
    let mut unreachable = function(
        vec![],
        Type::Unit,
        vec![instruction(3, Operation::Literal(Value::Unit))],
        Terminator::Return(ValueId(3)),
    );
    unreachable.blocks.push(invalid.blocks[0].clone());
    assert_eq!(
        validate(vec![unreachable]).unwrap_err(),
        UnitError::Function {
            function: FunctionId(0),
            error: ValidationError::ReadOnlyReference(ValueId(0))
        }
    );
    let error = CompilationUnit::validate_with_records(
        vec![],
        vec![],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "ref".into(),
                ty: ro,
            }],
        }],
    )
    .unwrap_err();
    assert_eq!(
        error,
        UnitError::Records(RecordError::ReferenceField {
            record: RecordId(0),
            field: 0
        })
    );
}

#[test]
fn nested_project_captures_identity_before_link_and_new_write() {
    let rw = reference(RecordAccess::ReadWrite);
    let parent_type = Type::RecordRef {
        record: RecordId(1),
        access: RecordAccess::ReadWrite,
    };
    let mut all_layouts = layouts();
    all_layouts.push(RecordLayout {
        fields: vec![RecordField {
            name: "child".into(),
            ty: Type::Record(RecordId(0)),
        }],
    });
    let unit = CompilationUnit::validate_with_records(
        vec![function(
            vec![parent_type, rw],
            Type::Record(RecordId(1)),
            vec![
                instruction(
                    2,
                    Operation::RecordProject {
                        record: ValueId(0),
                        field: 0,
                    },
                ),
                instruction(
                    3,
                    Operation::RecordLink {
                        record: ValueId(0),
                        field: 0,
                        value: ValueId(1),
                    },
                ),
                instruction(4, Operation::Literal(word(6))),
                instruction(
                    5,
                    Operation::RecordWrite {
                        record: ValueId(2),
                        field: 0,
                        value: ValueId(4),
                    },
                ),
                instruction(6, Operation::RecordSnapshot(ValueId(0))),
            ],
            Terminator::Return(ValueId(6)),
        )],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        all_layouts,
    )
    .unwrap();
    let mut storage = unit.record_storage();
    let parent = storage
        .allocate(
            RecordId(1),
            vec![Value::record(RecordId(0), vec![word(4)])],
            RecordAccess::ReadWrite,
        )
        .unwrap();
    let captured = storage.project(&parent, 0).unwrap();
    let replacement = storage
        .allocate(RecordId(0), vec![word(9)], RecordAccess::ReadWrite)
        .unwrap();
    assert_eq!(
        unit.execute_in_storage(
            FunctionId(0),
            &[
                Value::RecordRef(parent.clone()),
                Value::RecordRef(replacement.clone())
            ],
            100,
            &mut storage
        ),
        Ok(Value::record(
            RecordId(1),
            vec![Value::record(RecordId(0), vec![word(9)])]
        ))
    );
    assert_eq!(storage.read_scalar(&captured, 0).unwrap(), word(6));
    assert!(storage.project(&parent, 0).unwrap().aliases(&replacement));
}

#[test]
fn simultaneous_edges_transfer_handle_identity_without_snapshotting() {
    let rw = reference(RecordAccess::ReadWrite);
    let mut f = function(
        vec![rw, rw],
        Type::Unit,
        vec![],
        Terminator::Jump(Edge {
            target: BlockId(1),
            arguments: vec![ValueId(1), ValueId(0)],
        }),
    );
    f.blocks.push(Block {
        parameters: vec![(ValueId(2), rw), (ValueId(3), rw)],
        instructions: vec![
            instruction(4, Operation::Literal(word(12))),
            instruction(
                5,
                Operation::RecordWrite {
                    record: ValueId(2),
                    field: 0,
                    value: ValueId(4),
                },
            ),
        ],
        terminator: Terminator::Return(ValueId(5)),
    });
    let unit = validate(vec![f]).unwrap();
    let mut storage = unit.record_storage();
    let first = storage
        .allocate(RecordId(0), vec![word(1)], RecordAccess::ReadWrite)
        .unwrap();
    let second = storage
        .allocate(RecordId(0), vec![word(2)], RecordAccess::ReadWrite)
        .unwrap();
    assert_eq!(
        unit.execute_in_storage(
            FunctionId(0),
            &[
                Value::RecordRef(first.clone()),
                Value::RecordRef(second.clone())
            ],
            100,
            &mut storage
        ),
        Ok(Value::Unit)
    );
    assert_eq!(storage.read_scalar(&first, 0).unwrap(), word(1));
    assert_eq!(storage.read_scalar(&second, 0).unwrap(), word(12));
}
