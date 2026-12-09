//! Storage API tests only: no source frontend or Core opcode admission yet.
use core_ir::*;

fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn unit(profile: PointerWidth) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        vec![Function {
            parameters: vec![],
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![],
                instructions: vec![Instruction {
                    result: ValueId(0),
                    operation: Operation::Literal(Value::Unit),
                }],
                terminator: Terminator::Return(ValueId(0)),
            }],
        }],
        vec![Export {
            name: "noop".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        vec![
            RecordLayout {
                fields: vec![
                    RecordField {
                        name: "saved".into(),
                        ty: Type::UInt(UInt::U32),
                    },
                    RecordField {
                        name: "child".into(),
                        ty: Type::Record(RecordId(1)),
                    },
                ],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "value".into(),
                    ty: Type::UInt(UInt::U32),
                }],
            },
            RecordLayout {
                fields: vec![RecordField {
                    name: "index".into(),
                    ty: Type::UInt(UInt::Usize),
                }],
            },
            RecordLayout { fields: vec![] },
        ],
    )
    .unwrap()
}
fn child(n: u32) -> Value {
    Value::record(RecordId(1), vec![word(n)])
}

#[test]
fn aliases_observe_writes_and_explicit_snapshots_stay_immutable() {
    let unit = unit(PointerWidth::Bits64);
    let mut storage = unit.record_storage();
    let parent = storage
        .allocate(
            RecordId(0),
            vec![word(1), child(4)],
            RecordAccess::ReadWrite,
        )
        .unwrap();
    let captured = storage.project(&parent, 1).unwrap();
    let shared = captured.shared();
    assert!(shared.aliases(&captured));
    assert_eq!(shared.access(), RecordAccess::ReadOnly);
    let before = storage.snapshot(&parent).unwrap();
    storage.write_value(&captured, 0, word(5)).unwrap();
    assert_eq!(storage.read_scalar(&shared, 0).unwrap(), word(5));
    assert_eq!(before, Value::record(RecordId(0), vec![word(1), child(4)]));
    assert_eq!(
        storage.snapshot(&parent).unwrap(),
        Value::record(RecordId(0), vec![word(1), child(5)])
    );
    assert_eq!(
        storage.write_value(&shared, 0, word(6)),
        Err(StorageError::ReadOnly)
    );
    assert_eq!(storage.read_scalar(&captured, 0).unwrap(), word(5));
    assert_eq!(
        storage.project(&shared, 0),
        Err(StorageError::ExpectedRecordField)
    );
}

#[test]
fn captured_children_do_not_retarget_and_node_moves_do_not_snapshot() {
    let unit = unit(PointerWidth::Bits64);
    let mut storage = unit.record_storage();
    let parent = storage
        .allocate(
            RecordId(0),
            vec![word(1), child(4)],
            RecordAccess::ReadWrite,
        )
        .unwrap();
    let old = storage.project(&parent, 1).unwrap();
    let new = storage
        .allocate(RecordId(1), vec![word(9)], RecordAccess::ReadWrite)
        .unwrap();
    storage.replace_record_field(&parent, 1, &new).unwrap();
    assert!(storage.project(&parent, 1).unwrap().aliases(&new));
    assert!(!old.aliases(&new));
    storage.write_value(&old, 0, word(6)).unwrap();
    assert_eq!(storage.read_scalar(&old, 0).unwrap(), word(6));
    assert_eq!(
        storage.snapshot(&parent).unwrap(),
        Value::record(RecordId(0), vec![word(1), child(9)])
    );
    storage.write_value(&new, 0, word(10)).unwrap();
    assert_eq!(
        storage.snapshot(&parent).unwrap(),
        Value::record(RecordId(0), vec![word(1), child(10)])
    );
    assert_eq!(
        storage.replace_record_field(&parent, 1, &old.shared()),
        Err(StorageError::ReadOnly)
    );
    storage.write_value(&parent, 1, child(12)).unwrap();
    assert!(!storage.project(&parent, 1).unwrap().aliases(&new));
    assert_eq!(storage.read_scalar(&new, 0).unwrap(), word(10));
}

#[test]
fn invalid_writes_and_foreign_handles_cannot_change_typed_storage() {
    let unit = unit(PointerWidth::Bits64);
    let mut storage = unit.record_storage();
    let parent = storage
        .allocate(
            RecordId(0),
            vec![word(1), child(4)],
            RecordAccess::ReadWrite,
        )
        .unwrap();
    let before = storage.snapshot(&parent).unwrap();
    assert_eq!(
        storage.write_value(&parent, 0, Value::Bool(true)),
        Err(StorageError::ValueShape)
    );
    assert_eq!(
        storage.write_value(
            &parent,
            0,
            Value::UInt {
                ty: UInt::U32,
                value: u64::from(u32::MAX) + 1
            }
        ),
        Err(StorageError::ValueRange)
    );
    assert_eq!(
        storage.write_value(&parent, 1, Value::record(RecordId(3), vec![])),
        Err(StorageError::ValueShape)
    );
    assert_eq!(
        storage.write_value(&parent, 2, word(9)),
        Err(StorageError::UnknownField {
            record: RecordId(0),
            field: 2
        })
    );
    assert_eq!(
        storage.read_scalar(&parent, 1),
        Err(StorageError::ExpectedScalarField)
    );
    assert_eq!(storage.snapshot(&parent).unwrap(), before);
    let mut other = unit.record_storage();
    assert_eq!(other.snapshot(&parent), Err(StorageError::ForeignHandle));
    assert_eq!(
        other.write_value(&parent, 0, word(2)),
        Err(StorageError::ForeignHandle)
    );
    let external = other
        .allocate(RecordId(1), vec![word(8)], RecordAccess::ReadWrite)
        .unwrap();
    assert_eq!(
        storage.replace_record_field(&parent, 1, &external),
        Err(StorageError::ForeignHandle)
    );
    assert_eq!(storage.snapshot(&parent).unwrap(), before);
}

#[test]
fn pointer_profiles_and_nominal_shapes_apply_before_allocation() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(profile);
        let mut storage = unit.record_storage();
        assert_eq!(storage.profile(), profile);
        assert_eq!(
            storage.allocate(RecordId(99), vec![], RecordAccess::ReadWrite),
            Err(StorageError::UnknownRecord(RecordId(99)))
        );
        assert_eq!(
            storage.allocate(RecordId(1), vec![], RecordAccess::ReadWrite),
            Err(StorageError::ValueShape)
        );
        let value = Value::UInt {
            ty: UInt::Usize,
            value: u64::from(u32::MAX) + 1,
        };
        let result = storage.allocate(RecordId(2), vec![value.clone()], RecordAccess::ReadWrite);
        match profile {
            PointerWidth::Bits32 => assert_eq!(result, Err(StorageError::ValueRange)),
            PointerWidth::Bits64 => {
                assert_eq!(storage.read_scalar(&result.unwrap(), 0).unwrap(), value)
            }
        }
        let a = storage
            .allocate(RecordId(3), vec![], RecordAccess::ReadWrite)
            .unwrap();
        let b = storage
            .allocate(RecordId(3), vec![], RecordAccess::ReadWrite)
            .unwrap();
        assert!(!a.aliases(&b));
        assert_eq!(
            storage.snapshot(&a).unwrap(),
            Value::record(RecordId(3), vec![])
        );
    }
}
