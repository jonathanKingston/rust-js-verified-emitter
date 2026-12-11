//! Scoped typed target fixture. No Rust/LLBC admission or full restore codec.
use backend_js::{CheckedWireImport, WireFieldTarget, lower_unit_with_wire_targets};
use core_ir::*;
use std::sync::Arc;
const UINT: Type = Type::UInt(UInt::U32);
const RECORD: RecordId = RecordId(0);
fn instruction(result: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(result),
        operation,
    }
}
fn edge(target: usize) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: vec![],
    }
}
fn unit(backwards: bool) -> CompilationUnit {
    let some = Block {
        parameters: vec![(ValueId(2), Type::WireRecord(RECORD))],
        instructions: vec![
            instruction(
                3,
                Operation::HostCall {
                    capability: HostCapabilityId(1),
                    arguments: vec![ValueId(2)],
                },
            ),
            instruction(
                4,
                Operation::HostCall {
                    capability: HostCapabilityId(1),
                    arguments: vec![ValueId(2)],
                },
            ),
        ],
        terminator: Terminator::Return(ValueId(4)),
    };
    let matcher = Block {
        parameters: vec![(ValueId(5), Type::OptionalWireRecord(RECORD))],
        instructions: vec![],
        terminator: Terminator::MatchOptionalRecord {
            option: ValueId(5),
            some: edge(if backwards { 1 } else { 2 }),
            none: edge(3),
        },
    };
    let mut blocks = vec![Block {
        parameters: vec![],
        instructions: vec![
            instruction(0, Operation::Literal(Value::Str(Arc::from("saved")))),
            instruction(
                1,
                Operation::HostCall {
                    capability: HostCapabilityId(0),
                    arguments: vec![ValueId(0)],
                },
            ),
        ],
        terminator: Terminator::Jump(Edge {
            target: BlockId(if backwards { 2 } else { 1 }),
            arguments: vec![ValueId(1)],
        }),
    }];
    blocks.extend(if backwards {
        [some, matcher]
    } else {
        [matcher, some]
    });
    blocks.push(Block {
        parameters: vec![],
        instructions: vec![instruction(
            6,
            Operation::Literal(Value::UInt {
                ty: UInt::U32,
                value: 0,
            }),
        )],
        terminator: Terminator::Return(ValueId(6)),
    });
    CompilationUnit::validate_with_hosts(
        vec![Function {
            parameters: vec![],
            result: UINT,
            blocks,
        }],
        vec![Export {
            name: "read".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustScalars,
        PointerWidth::Bits64,
        vec![
            RecordLayout {
                fields: vec![
                    RecordField {
                        name: "version".into(),
                        ty: UINT,
                    },
                    RecordField {
                        name: "next_id".into(),
                        ty: UINT,
                    },
                    RecordField {
                        name: "tasks".into(),
                        ty: Type::Vector(VectorElement::Record(RecordId(1))),
                    },
                ],
            },
            RecordLayout {
                fields: vec![
                    RecordField {
                        name: "id".into(),
                        ty: UINT,
                    },
                    RecordField {
                        name: "completed".into(),
                        ty: Type::Bool,
                    },
                    RecordField {
                        name: "title".into(),
                        ty: Type::String,
                    },
                ],
            },
        ],
        vec![],
        vec![
            HostCapability {
                name: "open".into(),
                parameters: vec![Type::Str],
                result: Type::OptionalWireRecord(RECORD),
            },
            HostCapability {
                name: "read_version".into(),
                parameters: vec![Type::WireRecord(RECORD)],
                result: UINT,
            },
        ],
    )
    .unwrap()
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let specifier = args
        .next()
        .ok_or("expected authorized checked module specifier")?;
    let route = args.next().ok_or("expected forward or dispatcher")?;
    let backwards = match route.as_str() {
        "forward" => false,
        "dispatcher" => true,
        _ => return Err("unknown route".into()),
    };
    let unit = unit(backwards);
    let generated = lower_unit_with_wire_targets(
        &unit,
        &[],
        &[CheckedWireImport {
            capability: HostCapabilityId(0),
            specifier: &specifier,
            exported_name: "dom_read_json",
        }],
        &[WireFieldTarget {
            capability: HostCapabilityId(1),
            field: 0,
        }],
    )?;
    print!("{}", generated.source());
    Ok(())
}
