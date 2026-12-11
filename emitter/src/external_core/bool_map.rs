//! Ordered effects shared by validated live Boolean field traversals.
use super::{Effects, RO, RW};
use core_ir as c;

const BOOL: c::Type = c::Type::Bool;
const U32: c::Type = c::Type::UInt(c::UInt::U32);

pub(crate) struct BoolMapLayout {
    pub(crate) model: c::RecordId,
    pub(crate) row: c::RecordId,
    pub(crate) vector_field: usize,
    pub(crate) bool_field: usize,
}

pub(crate) fn lower_conditional_bool_map(
    layout: BoolMapLayout,
    effects: &mut Effects<'_>,
) -> c::Function {
    let BoolMapLayout {
        model,
        row,
        vector_field,
        bool_field: field,
    } = layout;
    let model_ref = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RW,
    });
    let row_ref = c::Type::External(c::ExternalType::Record {
        record: row,
        access: RW,
    });
    let observation = c::Type::External(c::ExternalType::DataObservation { record: row, field });
    let readonly_vector = c::Type::External(c::ExternalType::Vector {
        element: row,
        access: RO,
    });
    let writable_vector = c::Type::External(c::ExternalType::Vector {
        element: row,
        access: RW,
    });
    let capture_guard = effects.add(
        "set_all_guard_capture",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: vector_field,
            access: RO,
        },
        &[model_ref],
        readonly_vector,
    );
    let below_length = effects.add(
        "set_all_guard",
        c::ExternalEffect::IndexU32BelowLength { element: row },
        &[readonly_vector, U32],
        BOOL,
    );
    let capture_index = effects.add(
        "set_all_index_capture",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: vector_field,
            access: RW,
        },
        &[model_ref],
        writable_vector,
    );
    let index = effects.add(
        "set_all_index",
        c::ExternalEffect::IndexU32Record {
            element: row,
            access: RW,
        },
        &[writable_vector, U32],
        row_ref,
    );
    let read = effects.add(
        "set_all_read",
        c::ExternalEffect::ReadDataField {
            record: row,
            field,
            access: RW,
        },
        &[row_ref],
        observation,
    );
    let equals = effects.add(
        "set_all_equals",
        c::ExternalEffect::EqualsBool { record: row, field },
        &[observation, BOOL],
        BOOL,
    );
    let write = effects.add(
        "set_all_write",
        c::ExternalEffect::WriteDataField { record: row, field },
        &[row_ref, BOOL],
        c::Type::Unit,
    );

    let literal = |id, value| instruction(id, c::Operation::Literal(c::Value::Bool(value)));
    let frame = |model, input, changed, cursor| {
        vec![
            (c::ValueId(model), model_ref),
            (c::ValueId(input), BOOL),
            (c::ValueId(changed), BOOL),
            (c::ValueId(cursor), U32),
        ]
    };
    c::Function {
        parameters: vec![model_ref, BOOL],
        result: BOOL,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), model_ref), (c::ValueId(1), BOOL)],
                instructions: vec![literal(2, false), word(3, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2, 3])),
            },
            c::Block {
                parameters: frame(4, 5, 6, 7),
                instructions: vec![host(8, capture_guard, &[4]), host(9, below_length, &[8, 7])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(9),
                    yes: edge(2, &[4, 5, 6, 7]),
                    no: edge(5, &[6]),
                },
            },
            c::Block {
                parameters: frame(10, 11, 12, 13),
                instructions: vec![
                    // Indexing sees a second live capture even when it differs
                    // from the array used by the guard.
                    host(14, capture_index, &[10]),
                    host(15, index, &[14, 13]),
                    host(16, read, &[15]),
                    host(17, equals, &[16, 11]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(17),
                    yes: edge(4, &[10, 11, 12, 13]),
                    no: edge(3, &[10, 11, 13, 15]),
                },
            },
            c::Block {
                parameters: vec![
                    (c::ValueId(18), model_ref),
                    (c::ValueId(19), BOOL),
                    (c::ValueId(20), U32),
                    (c::ValueId(21), row_ref),
                ],
                instructions: vec![host(22, write, &[21, 19]), literal(23, true)],
                terminator: c::Terminator::Jump(edge(4, &[18, 19, 23, 20])),
            },
            c::Block {
                parameters: frame(24, 25, 26, 27),
                instructions: vec![
                    word(28, 1),
                    instruction(
                        29,
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: c::ValueId(27),
                            right: c::ValueId(28),
                        },
                    ),
                ],
                terminator: c::Terminator::Jump(edge(1, &[24, 25, 26, 29])),
            },
            c::Block {
                parameters: vec![(c::ValueId(30), BOOL)],
                instructions: vec![],
                terminator: c::Terminator::Return(c::ValueId(30)),
            },
        ],
    }
}

fn instruction(id: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(id),
        operation,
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

fn edge(block: usize, arguments: &[usize]) -> c::Edge {
    c::Edge {
        target: c::BlockId(block),
        arguments: arguments.iter().copied().map(c::ValueId).collect(),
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
