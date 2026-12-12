//! Lower the witnessed title edit on the captured external Model.
use super::{Effects, RO, RW, U32, call, edge, host, instruction, word};
type Result<T> = std::result::Result<T, String>;
use crate::{llbc as l, scalar_core::owned_text::projected_mut::edits::model_title::Witness};
use core_ir as c;
use std::collections::BTreeMap;

const BOOL: c::Type = c::Type::Bool;
const STR: c::Type = c::Type::Str;

pub(crate) fn lower(
    witness: &Witness,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    (app, editing_field): (c::RecordId, usize),
    (remove_source, remove): (l::Id, c::FunctionId),
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    build(
        witness,
        layouts,
        Some((app, editing_field)),
        (remove_source, remove),
        effects,
    )
}

pub(crate) fn checked_id(
    witness: &Witness,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    remove: (l::Id, c::FunctionId),
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    build(witness, layouts, None, remove, effects)
}

fn build(
    witness: &Witness,
    layouts: &BTreeMap<l::Id, c::RecordId>,
    observed: Option<(c::RecordId, usize)>,
    (remove_source, remove): (l::Id, c::FunctionId),
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    if witness.remove != remove_source || effects.function == remove {
        return Err("Model edit requires the checked private remove dependency".into());
    }
    let nominal = |id| {
        layouts
            .get(&id)
            .copied()
            .ok_or("Model edit requires the exact checked Model and Task layouts")
    };
    let model = nominal(witness.model)?;
    let task = nominal(witness.task)?;
    if model == task || observed.is_some_and(|(app, _)| app == model || app == task) {
        return Err("Model edit requires distinct App, Model, and Task layouts".into());
    }
    let model_ref = record(model);
    let task_ref = record(task);
    let seen_id = observed.map_or(U32, |(app, field)| observation(app, field));
    let row_id = observation(task, witness.id_field);
    let vector = |access| {
        c::Type::External(c::ExternalType::Vector {
            element: task,
            access,
        })
    };
    let readonly = vector(RO);
    let writable = vector(RW);
    let capture_guard = effects.add(
        "edit_capture_guard",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: witness.vector_field,
            access: RO,
        },
        &[model_ref],
        readonly,
    );
    let length_guard = effects.add(
        "edit_guard",
        c::ExternalEffect::IndexU32BelowLength { element: task },
        &[readonly, U32],
        BOOL,
    );
    let capture_index = effects.add(
        "edit_capture_index",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: witness.vector_field,
            access: RW,
        },
        &[model_ref],
        writable,
    );
    let index = effects.add(
        "edit_index_mut",
        c::ExternalEffect::IndexU32Record {
            element: task,
            access: RW,
        },
        &[writable, U32],
        task_ref,
    );
    let read = effects.add(
        "edit_read_id",
        c::ExternalEffect::ReadU32Field {
            record: task,
            field: witness.id_field,
            access: RW,
        },
        &[task_ref],
        row_id,
    );
    let equal = effects.add(
        "edit_compare_id",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[row_id, seen_id],
        BOOL,
    );
    let write = effects.add(
        "edit_write_title",
        c::ExternalEffect::WriteDataField {
            record: task,
            field: witness.title_field,
        },
        &[task_ref, c::Type::String],
        c::Type::Unit,
    );

    let v = c::ValueId;
    let inputs = [model_ref, seen_id, STR];
    let loop_frame = [model_ref, seen_id, STR, U32];
    let parameters = |first: usize, types: &[c::Type]| {
        types
            .iter()
            .copied()
            .enumerate()
            .map(|(offset, ty)| (v(first + offset), ty))
            .collect()
    };
    let literal = |id, value| instruction(id, c::Operation::Literal(c::Value::Bool(value)));
    Ok(c::Function {
        parameters: inputs.to_vec(),
        result: BOOL,
        blocks: vec![
            c::Block {
                parameters: parameters(0, &inputs),
                instructions: vec![
                    instruction(3, c::Operation::StrTrim(v(2))),
                    instruction(4, c::Operation::StrIsEmpty(v(3))),
                    word(5, 0),
                ],
                terminator: c::Terminator::Branch {
                    condition: v(4),
                    yes: edge(1, &[0, 1]),
                    no: edge(2, &[0, 1, 3, 5]),
                },
            },
            c::Block {
                parameters: parameters(6, &inputs[..2]),
                instructions: vec![call(8, remove, &[6, 7])],
                terminator: c::Terminator::Return(v(8)),
            },
            c::Block {
                parameters: parameters(9, &loop_frame),
                instructions: vec![
                    host(13, capture_guard, &[9]),
                    host(14, length_guard, &[13, 12]),
                ],
                terminator: c::Terminator::Branch {
                    condition: v(14),
                    yes: edge(3, &[9, 10, 11, 12]),
                    no: edge(6, &[]),
                },
            },
            c::Block {
                parameters: parameters(15, &loop_frame),
                instructions: vec![
                    // The index loan observes the projected vector again, after
                    // the guard's length access and any of its getter effects.
                    host(19, capture_index, &[15]),
                    host(20, index, &[19, 18]),
                    host(21, read, &[20]),
                    host(22, equal, &[21, 16]),
                ],
                terminator: c::Terminator::Branch {
                    condition: v(22),
                    yes: edge(4, &[20, 17]),
                    no: edge(5, &[15, 16, 17, 18]),
                },
            },
            c::Block {
                parameters: parameters(23, &[task_ref, STR]),
                instructions: vec![
                    instruction(25, c::Operation::StringFromStr(v(24))),
                    // The witness authenticated standard allocation-only String
                    // glue. No JavaScript getter is inserted for the old title.
                    host(26, write, &[23, 25]),
                    literal(27, true),
                ],
                terminator: c::Terminator::Return(v(27)),
            },
            c::Block {
                parameters: parameters(28, &loop_frame),
                instructions: vec![
                    word(32, 1),
                    instruction(
                        33,
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: v(31),
                            right: v(32),
                        },
                    ),
                ],
                terminator: c::Terminator::Jump(edge(2, &[28, 29, 30, 33])),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![literal(34, false)],
                terminator: c::Terminator::Return(v(34)),
            },
        ],
    })
}

fn record(record: c::RecordId) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access: RW })
}

fn observation(record: c::RecordId, field: usize) -> c::Type {
    c::Type::External(c::ExternalType::U32Observation { record, field })
}

#[cfg(test)]
mod tests;
