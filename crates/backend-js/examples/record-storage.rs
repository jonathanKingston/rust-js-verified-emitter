//! Handbuilt Core diagnostic; no Rust mutable frontend or public reference ABI.
use core_ir::*;
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn t(kind: UInt) -> Type {
    Type::UInt(kind)
}
fn op(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn field(name: &str, ty: Type) -> RecordField {
    RecordField {
        name: name.into(),
        ty,
    }
}
fn function(
    parameters: Vec<Type>,
    result: Type,
    instructions: Vec<Instruction>,
    returned: usize,
) -> Function {
    Function {
        blocks: vec![Block {
            parameters: parameters
                .iter()
                .copied()
                .enumerate()
                .map(|(n, t)| (v(n), t))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn unit(
    functions: Vec<Function>,
    records: Vec<RecordLayout>,
    profile: PointerWidth,
) -> CompilationUnit {
    CompilationUnit::validate_with_records(
        functions,
        vec![Export {
            name: "run".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        profile,
        records,
    )
    .unwrap()
}
fn snapshots(kind: UInt, profile: PointerWidth) -> CompilationUnit {
    unit(
        vec![function(
            vec![t(kind), t(kind)],
            Type::Record(RecordId(1)),
            vec![
                op(
                    2,
                    Operation::Record {
                        record: RecordId(0),
                        fields: vec![v(0)],
                    },
                ),
                op(
                    3,
                    Operation::RecordAllocate {
                        value: v(2),
                        access: RecordAccess::ReadWrite,
                    },
                ),
                op(4, Operation::RecordShare(v(3))),
                op(5, Operation::RecordSnapshot(v(4))),
                op(
                    6,
                    Operation::RecordWrite {
                        record: v(3),
                        field: 0,
                        value: v(1),
                    },
                ),
                op(
                    7,
                    Operation::RecordRead {
                        record: v(4),
                        field: 0,
                    },
                ),
                op(8, Operation::RecordSnapshot(v(3))),
                op(
                    9,
                    Operation::Record {
                        record: RecordId(1),
                        fields: vec![v(5), v(8), v(7)],
                    },
                ),
            ],
            9,
        )],
        vec![
            RecordLayout {
                fields: vec![field("value", t(kind))],
            },
            RecordLayout {
                fields: vec![
                    field("before", Type::Record(RecordId(0))),
                    field("after", Type::Record(RecordId(0))),
                    field("observed", t(kind)),
                ],
            },
        ],
        profile,
    )
}
fn main() {
    let lane = std::env::args().nth(1).expect("explicit scalar lane");
    let (kind, profile) = match lane.as_str() {
        "u8" => (UInt::U8, PointerWidth::Bits32),
        "u32" => (UInt::U32, PointerWidth::Bits64),
        "usize32" => (UInt::Usize, PointerWidth::Bits32),
        "usize64" => (UInt::Usize, PointerWidth::Bits64),
        _ => panic!("unknown lane"),
    };
    let unit = snapshots(kind, profile);
    print!("{}", backend_js::lower_unit(&unit).unwrap().source());
}
