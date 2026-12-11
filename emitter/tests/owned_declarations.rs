//! Core result shapes are declared without widening the public input policy.
use core_ir::*;

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}

#[test]
fn owned_vector_and_enum_fields_have_exact_result_declarations() {
    let tasks = VectorElement::Record(RecordId(0));
    let counts = VectorElement::UInt(UInt::Usize);
    let filter = EnumId(0);
    let model = RecordId(1);
    let function = Function {
        parameters: vec![],
        result: Type::Record(model),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                instruction(0, Operation::VectorEmpty(tasks)),
                instruction(
                    1,
                    Operation::EnumConstruct {
                        layout: filter,
                        discriminant: 8,
                    },
                ),
                instruction(2, Operation::VectorEmpty(counts)),
                instruction(3, Operation::OptionalU32None),
                instruction(
                    4,
                    Operation::Record {
                        record: model,
                        fields: vec![ValueId(0), ValueId(1), ValueId(2), ValueId(3)],
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(4)),
        }],
    };
    for (profile, counts) in [
        (PointerWidth::Bits32, "number"),
        (PointerWidth::Bits64, "number | bigint"),
    ] {
        let unit = CompilationUnit::validate_with_layouts(
            vec![function.clone()],
            vec![Export {
                name: "model".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            profile,
            vec![
                RecordLayout {
                    fields: vec![RecordField {
                        name: "title".into(),
                        ty: Type::String,
                    }],
                },
                RecordLayout {
                    fields: vec![
                        RecordField {
                            name: "tasks".into(),
                            ty: Type::Vector(tasks),
                        },
                        RecordField {
                            name: "filter".into(),
                            ty: Type::Enum(filter),
                        },
                        RecordField {
                            name: "counts".into(),
                            ty: Type::Vector(VectorElement::UInt(UInt::Usize)),
                        },
                        RecordField {
                            name: "editing".into(),
                            ty: Type::OptionalU32,
                        },
                    ],
                },
            ],
            vec![EnumLayout {
                discriminants: vec![8, 0, u32::MAX],
            }],
        )
        .unwrap();
        assert_eq!(
            llbc_emit_js::declarations::emit(&unit).unwrap(),
            format!(
                "type $Record0 = {{ \"title\": string }};\ntype $Record1 = {{ \"tasks\": Array<$Record0>; \"filter\": 8 | 0 | 4294967295; \"counts\": Array<{counts}>; \"editing\": null | {{ value: number }} }};\nexport function model(): $Record1;\n"
            )
        );
    }
}

#[test]
fn owned_result_support_keeps_enum_and_vector_parameters_private() {
    for ty in [Type::Enum(EnumId(0)), Type::Vector(VectorElement::Bool)] {
        let function = Function {
            parameters: vec![ty],
            result: ty,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), ty)],
                instructions: vec![],
                terminator: Terminator::Return(ValueId(0)),
            }],
        };
        let unit = CompilationUnit::validate_with_layouts(
            vec![function],
            vec![Export {
                name: "identity".into(),
                function: FunctionId(0),
            }],
            Boundary::CheckedRustScalars,
            PointerWidth::Bits64,
            vec![],
            vec![EnumLayout {
                discriminants: vec![0],
            }],
        )
        .unwrap();
        assert_eq!(
            llbc_emit_js::declarations::emit(&unit).unwrap_err(),
            "public declaration requires admitted scalar parameters"
        );
    }
}

#[test]
fn direct_public_optional_u32_results_remain_refused() {
    let function = Function {
        parameters: vec![],
        result: Type::OptionalU32,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![instruction(0, Operation::OptionalU32None)],
            terminator: Terminator::Return(ValueId(0)),
        }],
    };
    let unit = CompilationUnit::validate(
        vec![function],
        vec![Export {
            name: "optional".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
    )
    .unwrap();
    assert_eq!(
        llbc_emit_js::declarations::emit(&unit).unwrap_err(),
        "direct public optional u32 results are refused",
    );
}
