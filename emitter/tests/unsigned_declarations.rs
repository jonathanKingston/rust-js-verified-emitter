//! Handbuilt Core interface coverage; no source frontend admission is implied.
use core_ir::*;

fn identity(ty: Type) -> Function {
    Function {
        parameters: vec![ty],
        result: ty,
        blocks: vec![Block {
            parameters: vec![(ValueId(0), ty)],
            instructions: vec![],
            terminator: Terminator::Return(ValueId(0)),
        }],
    }
}

fn unit(function: Function, profile: PointerWidth, records: Vec<RecordLayout>) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        vec![function],
        vec![Export {
            name: "identity".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        records,
    )
    .unwrap()
}

#[test]
fn unsigned_public_declarations_follow_the_units_explicit_pointer_profile() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for ty in [UInt::U8, UInt::U32, UInt::Usize] {
            let expected = if ty == UInt::Usize && profile == PointerWidth::Bits64 {
                "number | bigint"
            } else {
                "number"
            };
            let declarations =
                llbc_emit_js::declarations::emit(&unit(identity(Type::UInt(ty)), profile, vec![]))
                    .unwrap();
            assert_eq!(
                declarations,
                format!("export function identity(p0: {expected}): {expected};\n")
            );
        }
    }
}

#[test]
fn unsigned_record_results_use_the_same_profile_contract() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let byte = Type::UInt(UInt::U8);
        let size = Type::UInt(UInt::Usize);
        let record = Type::Record(RecordId(0));
        let function = Function {
            parameters: vec![byte, size],
            result: record,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), byte), (ValueId(1), size)],
                instructions: vec![Instruction {
                    result: ValueId(2),
                    operation: Operation::Record {
                        record: RecordId(0),
                        fields: vec![ValueId(0), ValueId(1)],
                    },
                }],
                terminator: Terminator::Return(ValueId(2)),
            }],
        };
        let declarations = llbc_emit_js::declarations::emit(&unit(
            function,
            profile,
            vec![RecordLayout {
                fields: vec![
                    RecordField {
                        name: "byte".into(),
                        ty: byte,
                    },
                    RecordField {
                        name: "size".into(),
                        ty: size,
                    },
                ],
            }],
        ))
        .unwrap();
        let size = if profile == PointerWidth::Bits64 {
            "number | bigint"
        } else {
            "number"
        };
        assert_eq!(
            declarations,
            format!(
                "type $Record0 = {{ \"byte\": number; \"size\": {size} }};\nexport function identity(p0: number, p1: {size}): $Record0;\n"
            )
        );
    }
}

#[test]
fn public_aggregate_and_unit_parameters_remain_refused() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for (ty, records) in [
            (Type::Unit, vec![]),
            (
                Type::Record(RecordId(0)),
                vec![RecordLayout { fields: vec![] }],
            ),
        ] {
            assert_eq!(
                llbc_emit_js::declarations::emit(&unit(identity(ty), profile, records)),
                Err("public declaration requires admitted scalar parameters".into())
            );
        }
    }
}

#[test]
fn private_storage_results_have_no_public_declaration() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for access in [RecordAccess::ReadOnly, RecordAccess::ReadWrite] {
            let ty = Type::RecordRef {
                record: RecordId(0),
                access,
            };
            let function = Function {
                parameters: vec![],
                result: ty,
                blocks: vec![Block {
                    parameters: vec![],
                    instructions: vec![
                        Instruction {
                            result: ValueId(0),
                            operation: Operation::Record {
                                record: RecordId(0),
                                fields: vec![],
                            },
                        },
                        Instruction {
                            result: ValueId(1),
                            operation: Operation::RecordAllocate {
                                value: ValueId(0),
                                access,
                            },
                        },
                    ],
                    terminator: Terminator::Return(ValueId(1)),
                }],
            };
            assert_eq!(
                llbc_emit_js::declarations::emit(&unit(
                    function,
                    profile,
                    vec![RecordLayout { fields: vec![] }]
                )),
                Err("public declaration does not support storage references".into())
            );
        }
    }
}

#[test]
fn private_array_parameters_and_results_have_no_public_declaration() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for element in [UInt::U8, UInt::U32, UInt::Usize] {
            let ty = Type::Array { element, length: 0 };
            let empty = Function {
                parameters: vec![],
                result: ty,
                blocks: vec![Block {
                    parameters: vec![],
                    instructions: vec![Instruction {
                        result: ValueId(0),
                        operation: Operation::Array {
                            element,
                            values: vec![],
                        },
                    }],
                    terminator: Terminator::Return(ValueId(0)),
                }],
            };
            for function in [identity(ty), empty] {
                assert_eq!(
                    llbc_emit_js::declarations::emit(&unit(function, profile, vec![])),
                    Err("array declarations require separate backend admission".into())
                );
            }
        }
    }
}
