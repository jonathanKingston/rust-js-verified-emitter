//! Core storage is implemented first; this backend stage must refuse it.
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
fn unused_and_unreachable_storage_never_silently_enters_javascript() {
    let used = unit(instructions(), vec![]);
    assert!(matches!(
        backend_js::lower_unit(&used),
        Err(backend_js::LoweringError::UnsupportedOperation(ValueId(2)))
    ));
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
    assert!(matches!(
        backend_js::lower_unit(&dead),
        Err(backend_js::LoweringError::UnsupportedOperation(ValueId(2)))
    ));
}
