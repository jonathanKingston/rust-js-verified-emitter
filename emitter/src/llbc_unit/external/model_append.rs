//! The scoped source schedule for a string-gated append followed by an increment.
use super::{Effects, RW};
use crate::scalar_core::owned_text::projected_mut::schedule::Schedule;
use core_ir as c;

const U32: c::Type = c::Type::UInt(c::UInt::U32);
const BOOL: c::Type = c::Type::Bool;
const STR: c::Type = c::Type::Str;

fn instruction(id: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(id),
        operation,
    }
}

fn host(id: usize, capability: c::HostCapabilityId, arguments: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::HostCall {
            capability,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

fn edge(target: usize, arguments: &[usize]) -> c::Edge {
    c::Edge {
        target: c::BlockId(target),
        arguments: arguments.iter().copied().map(c::ValueId).collect(),
    }
}

fn word(id: usize, value: u32) -> c::Instruction {
    instruction(
        id,
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: value.into(),
        }),
    )
}

pub(super) fn lower(
    schedule: &Schedule,
    model: c::RecordId,
    element: c::RecordId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let field = schedule.scalar_field;
    let record = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RW,
    });
    let observation = c::Type::External(c::ExternalType::U32Observation {
        record: model,
        field,
    });
    let vector = c::Type::External(c::ExternalType::Vector {
        element,
        access: RW,
    });
    let read = effects.add(
        "read_u32",
        c::ExternalEffect::ReadU32Field {
            record: model,
            field,
            access: RW,
        },
        &[record],
        observation,
    );
    let equals = effects.add(
        "equals_u32",
        c::ExternalEffect::EqualsU32 {
            record: model,
            field,
        },
        &[observation, U32],
        BOOL,
    );
    let capture = effects.add(
        "capture_vector",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: schedule.vector_field,
            access: RW,
        },
        &[record],
        vector,
    );
    let append = effects.add(
        "append",
        c::ExternalEffect::AppendRecord { element },
        &[vector, observation, BOOL, c::Type::String],
        c::Type::Unit,
    );
    let increment = effects.add(
        "checked_add",
        c::ExternalEffect::CheckedAddU32 {
            record: model,
            field,
        },
        &[observation, U32],
        observation,
    );
    let write = effects.add(
        "write",
        c::ExternalEffect::WriteU32Field {
            record: model,
            field,
        },
        &[record, observation],
        c::Type::Unit,
    );
    c::Function {
        parameters: vec![record, STR],
        result: BOOL,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), record), (c::ValueId(1), STR)],
                instructions: vec![
                    instruction(2, c::Operation::StrTrim(c::ValueId(1))),
                    instruction(3, c::Operation::StrIsEmpty(c::ValueId(2))),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(3),
                    yes: edge(1, &[]),
                    no: edge(2, &[0, 2]),
                },
            },
            c::Block {
                parameters: vec![],
                instructions: vec![instruction(4, c::Operation::Literal(c::Value::Bool(false)))],
                terminator: c::Terminator::Return(c::ValueId(4)),
            },
            c::Block {
                parameters: vec![(c::ValueId(5), record), (c::ValueId(6), STR)],
                instructions: vec![
                    host(7, read, &[5]),
                    word(8, u32::MAX),
                    host(9, equals, &[7, 8]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(9),
                    yes: edge(1, &[]),
                    no: edge(3, &[5, 6]),
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(10), record), (c::ValueId(11), STR)],
                instructions: vec![
                    host(12, read, &[10]),
                    host(13, capture, &[10]),
                    instruction(14, c::Operation::StringFromStr(c::ValueId(11))),
                    instruction(15, c::Operation::Literal(c::Value::Bool(false))),
                    host(16, append, &[13, 12, 15, 14]),
                    host(17, read, &[10]),
                    word(18, 1),
                    host(19, increment, &[17, 18]),
                    host(20, write, &[10, 19]),
                    instruction(21, c::Operation::Literal(c::Value::Bool(true))),
                ],
                terminator: c::Terminator::Return(c::ValueId(21)),
            },
        ],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::llbc as l;
    use crate::scalar_core::owned_text::projected_mut::schedule;
    use std::fs;

    #[test]
    #[ignore = "requires the pinned unchanged TodoMVC workspace LLBC"]
    fn unchanged_model_append_binds_original_witness_to_core() {
        let path = std::env::var_os("LLBC_DISPATCH_PREFIX_ACTUAL").unwrap();
        let source: l::Source = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
        let mut candidates = source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|declaration| {
                declaration
                    .item_meta
                    .name
                    .last()
                    .and_then(l::PathPart::ident)
                    == Some("add")
            })
            .filter_map(|decl| schedule::check_body(&source, decl.def_id).ok());
        let schedule = candidates.next().expect("the unchanged Model add");
        assert!(candidates.next().is_none());
        assert_eq!(
            [
                schedule.guard_read,
                schedule.element_read,
                schedule.capture_vector,
                schedule.append,
                schedule.increment,
                schedule.write
            ],
            [1953, 1962, 1966, 2001, 2005, 2007],
        );

        let model = c::RecordId(0);
        let item = c::RecordId(1);
        let root = c::FunctionId(0);
        let scoped = c::FunctionId(1);
        let mut capabilities = vec![];
        let mut abi = c::ExternalAbi {
            roots: vec![root],
            capabilities: vec![],
        };
        let append = lower(
            &schedule,
            model,
            item,
            &mut Effects {
                function: scoped,
                capabilities: &mut capabilities,
                abi: &mut abi,
            },
        );
        let input = append.parameters[0];
        let test_entry = c::Function {
            parameters: vec![input],
            result: c::Type::Unit,
            blocks: vec![c::Block {
                parameters: vec![(c::ValueId(0), input)],
                instructions: vec![
                    instruction(1, c::Operation::Literal(c::Value::Str(" x ".into()))),
                    instruction(
                        2,
                        c::Operation::Call {
                            function: scoped,
                            arguments: vec![c::ValueId(0), c::ValueId(1)],
                        },
                    ),
                    instruction(3, c::Operation::Literal(c::Value::Unit)),
                ],
                terminator: c::Terminator::Return(c::ValueId(3)),
            }],
        };
        let field = |name: &str, ty| c::RecordField {
            name: name.into(),
            ty,
        };
        let unit = c::CompilationUnit::validate_with_external_hosts(
            vec![test_entry, append],
            vec![c::Export {
                name: "test_drive".into(),
                function: root,
            }],
            source.translated.pointer_width().unwrap(),
            vec![
                c::RecordLayout {
                    fields: vec![
                        field("tasks", c::Type::Vector(c::VectorElement::Record(item))),
                        field("next_id", U32),
                        field("filter", c::Type::Enum(c::EnumId(0))),
                    ],
                },
                c::RecordLayout {
                    fields: vec![
                        field("id", U32),
                        field("done", BOOL),
                        field("title", c::Type::String),
                    ],
                },
            ],
            vec![c::EnumLayout {
                discriminants: vec![0, 1, 2],
            }],
            capabilities,
            abi,
        )
        .unwrap();
        let run = backend_js::lower_unit_with_external_targets(
            &unit,
            &[],
            &[],
            None,
            backend_js::CheckedExternalTargets {
                roots: &[root],
                effects: &[0, 1, 2, 3, 4, 5].map(c::HostCapabilityId),
            },
        )
        .unwrap();
        assert!(run.source().contains(".push("));
        assert!(run.source().contains("checkedSum"));
    }
}
