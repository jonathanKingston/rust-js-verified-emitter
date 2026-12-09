//! Closed internal storage is admitted; public and context-free references refuse.
use core_ir::*;
fn unit(instructions: Vec<Instruction>, extra: Vec<Block>) -> CompilationUnit {
    let mut blocks = vec![Block {
        parameters: vec![],
        instructions,
        terminator: Terminator::Return(ValueId(0)),
    }];
    blocks.extend(extra);
    CompilationUnit::validate_with_records(
        vec![Function {
            parameters: vec![],
            result: Type::Unit,
            blocks,
        }],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout { fields: vec![] }],
    )
    .unwrap()
}
fn instructions() -> Vec<Instruction> {
    vec![
        Instruction {
            result: ValueId(0),
            operation: Operation::Literal(Value::Unit),
        },
        Instruction {
            result: ValueId(1),
            operation: Operation::Record {
                record: RecordId(0),
                fields: vec![],
            },
        },
        Instruction {
            result: ValueId(2),
            operation: Operation::RecordAllocate {
                value: ValueId(1),
                access: RecordAccess::ReadWrite,
            },
        },
    ]
}
#[test]
fn closed_unused_and_unreachable_storage_has_generic_admission() {
    let used = unit(instructions(), vec![]);
    assert!(backend_js::lower_unit(&used).is_ok());
    let dead = unit(
        vec![Instruction {
            result: ValueId(0),
            operation: Operation::Literal(Value::Unit),
        }],
        vec![Block {
            parameters: vec![],
            instructions: instructions().into_iter().skip(1).collect(),
            terminator: Terminator::Trap(Trap::Explicit),
        }],
    );
    assert!(backend_js::lower_unit(&dead).is_ok());
}

#[test]
fn public_and_standalone_reference_signatures_still_refuse() {
    for access in [RecordAccess::ReadOnly, RecordAccess::ReadWrite] {
        let ty = Type::RecordRef {
            record: RecordId(0),
            access,
        };
        let unit = CompilationUnit::validate_with_records(
            vec![Function {
                parameters: vec![ty],
                result: ty,
                blocks: vec![Block {
                    parameters: vec![(ValueId(0), ty)],
                    instructions: vec![],
                    terminator: Terminator::Return(ValueId(0)),
                }],
            }],
            vec![Export {
                name: "run".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![RecordLayout { fields: vec![] }],
        )
        .unwrap();
        assert!(matches!(
            backend_js::lower_unit(&unit),
            Err(backend_js::LoweringError::UnsupportedSignature)
        ));
        assert!(matches!(
            backend_js::lower_scalar_private(&unit.functions()[0]),
            Err(backend_js::LoweringError::UnsupportedSignature)
        ));
    }
    let original = unit(instructions(), vec![]);
    let mut raw = original.functions()[0].ir().clone();
    raw.result = Type::RecordRef {
        record: RecordId(0),
        access: RecordAccess::ReadWrite,
    };
    raw.blocks[0].terminator = Terminator::Return(ValueId(2));
    let escaped = CompilationUnit::validate_with_records(
        vec![raw],
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![RecordLayout { fields: vec![] }],
    )
    .unwrap();
    assert!(matches!(
        backend_js::lower_unit(&escaped),
        Err(backend_js::LoweringError::UnsupportedSignature)
    ));
}
