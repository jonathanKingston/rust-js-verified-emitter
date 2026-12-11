//! Handbuilt Core private-array diagnostics; no Rust extraction/public array ABI.
use core_ir::*;
fn v(n: usize) -> ValueId {
    ValueId(n)
}
fn i(n: usize, operation: Operation) -> Instruction {
    Instruction {
        result: v(n),
        operation,
    }
}
fn literal(n: usize, ty: UInt, value: u64) -> Instruction {
    i(n, Operation::Literal(Value::UInt { ty, value }))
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
                .enumerate()
                .map(|(n, &ty)| (v(n), ty))
                .collect(),
            instructions,
            terminator: Terminator::Return(v(returned)),
        }],
        parameters,
        result,
    }
}
fn fixture(element: UInt, profile: PointerWidth) -> CompilationUnit {
    let scalar = Type::UInt(element);
    let index = Type::UInt(UInt::Usize);
    let max = match (element, profile) {
        (UInt::U8, _) => 255,
        (UInt::U32, _) | (UInt::Usize, PointerWidth::Bits32) => u32::MAX.into(),
        _ => u64::MAX,
    };
    let run = function(
        vec![index, scalar, scalar],
        Type::Record(RecordId(0)),
        vec![
            literal(3, element, max),
            i(
                4,
                Operation::Array {
                    element,
                    values: vec![v(1), v(3)],
                },
            ),
            i(5, Operation::Copy(v(4))),
            i(
                6,
                Operation::ArraySetCopy {
                    array: v(4),
                    index: v(0),
                    value: v(2),
                },
            ),
            i(
                7,
                Operation::ArraySetCopy {
                    array: v(6),
                    index: v(0),
                    value: v(1),
                },
            ),
            i(
                8,
                Operation::ArrayGet {
                    array: v(5),
                    index: v(0),
                },
            ),
            i(
                9,
                Operation::ArrayGet {
                    array: v(6),
                    index: v(0),
                },
            ),
            i(
                10,
                Operation::ArrayGet {
                    array: v(7),
                    index: v(0),
                },
            ),
            i(11, Operation::ArrayLength(v(4))),
            i(
                12,
                Operation::Record {
                    record: RecordId(0),
                    fields: vec![v(8), v(9), v(10), v(11)],
                },
            ),
        ],
        12,
    );
    let get = function(
        vec![index, scalar],
        scalar,
        vec![
            literal(2, element, max),
            i(
                3,
                Operation::Array {
                    element,
                    values: vec![v(1), v(2)],
                },
            ),
            i(
                4,
                Operation::ArrayGet {
                    array: v(3),
                    index: v(0),
                },
            ),
        ],
        4,
    );
    let length = function(
        vec![],
        index,
        vec![
            i(
                0,
                Operation::Array {
                    element,
                    values: vec![],
                },
            ),
            i(1, Operation::ArrayLength(v(0))),
        ],
        1,
    );
    let empty_get = function(
        vec![index],
        scalar,
        vec![
            i(
                1,
                Operation::Array {
                    element,
                    values: vec![],
                },
            ),
            i(
                2,
                Operation::ArrayGet {
                    array: v(1),
                    index: v(0),
                },
            ),
        ],
        2,
    );
    let empty_set = function(
        vec![index, scalar],
        index,
        vec![
            i(
                2,
                Operation::Array {
                    element,
                    values: vec![],
                },
            ),
            i(
                3,
                Operation::ArraySetCopy {
                    array: v(2),
                    index: v(0),
                    value: v(1),
                },
            ),
            i(4, Operation::ArrayLength(v(3))),
        ],
        4,
    );
    CompilationUnit::validate_with_records(
        vec![run, get, length, empty_get, empty_set],
        ["run", "get", "empty_length", "empty_get", "empty_set"]
            .into_iter()
            .enumerate()
            .map(|(n, name)| Export {
                name: name.into(),
                function: FunctionId(n),
            })
            .collect(),
        Boundary::CheckedRustScalars,
        profile,
        vec![RecordLayout {
            fields: vec![
                RecordField {
                    name: "before".into(),
                    ty: scalar,
                },
                RecordField {
                    name: "after".into(),
                    ty: scalar,
                },
                RecordField {
                    name: "newer".into(),
                    ty: scalar,
                },
                RecordField {
                    name: "length".into(),
                    ty: index,
                },
            ],
        }],
    )
    .unwrap()
}
fn main() {
    let lane = std::env::args().nth(1).expect("explicit lane");
    let (element, profile) = match lane.as_str() {
        "u8" => (UInt::U8, PointerWidth::Bits32),
        "u32" => (UInt::U32, PointerWidth::Bits64),
        "usize32" => (UInt::Usize, PointerWidth::Bits32),
        "usize64" => (UInt::Usize, PointerWidth::Bits64),
        _ => panic!("unknown lane"),
    };
    print!(
        "{}",
        backend_js::lower_unit(&fixture(element, profile))
            .unwrap()
            .source()
    );
}
