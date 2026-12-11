use core_ir::*;

#[test]
fn record_storage_checks_nominal_layout_and_discriminant_membership() {
    let record = RecordId(0);
    let expected = EnumId(0);
    let unit = CompilationUnit::validate_with_layouts(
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
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout {
            fields: vec![RecordField {
                name: "kind".into(),
                ty: Type::Enum(expected),
            }],
        }],
        vec![
            EnumLayout {
                discriminants: vec![0, 8],
            },
            EnumLayout {
                discriminants: vec![0, 8],
            },
        ],
    )
    .unwrap();
    let mut storage = unit.record_storage();
    let valid = Value::Enum {
        layout: expected,
        discriminant: 8,
    };
    let handle = storage
        .allocate(record, vec![valid.clone()], RecordAccess::ReadWrite)
        .unwrap();
    assert_eq!(
        storage.write_value(
            &handle,
            0,
            Value::Enum {
                layout: EnumId(1),
                discriminant: 8
            }
        ),
        Err(StorageError::ValueShape),
    );
    assert_eq!(
        storage.write_value(
            &handle,
            0,
            Value::Enum {
                layout: expected,
                discriminant: 9
            }
        ),
        Err(StorageError::ValueRange),
    );
    assert_eq!(storage.read_scalar(&handle, 0), Ok(valid));
}
