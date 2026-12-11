//! Render an isolated list, threading the original optional DOM cursor.
//! The detached rows are private to the page; their raw values remain late.
use super::{Effects, RO, U32, edge, host, instruction, word};
use crate::scalar_core::{
    RecordContext,
    render_header::{Header, tail::Tail},
};
use core_ir as c;

pub(super) struct Layout {
    element: c::RecordId,
    row: c::RecordId,
    row_id: usize,
    parent: c::RecordId,
    editing: usize,
}

impl Layout {
    #[allow(dead_code)]
    pub(super) fn from_source(
        header: &Header<'_>,
        tail: &Tail,
        editing: c::Type,
        records: &RecordContext<'_>,
    ) -> super::Result<Self> {
        let c::Type::External(c::ExternalType::OptionalU32Observation { record, field }) = editing
        else {
            return Err("render rows requires the checked editing field observation".into());
        };
        Ok(Self {
            element: *records
                .ids
                .get(&header.element)
                .ok_or("render rows missing Element")?,
            row: *records
                .ids
                .get(&tail.row)
                .ok_or("render rows missing Task")?,
            row_id: tail.id_field,
            parent: record,
            editing: field,
        })
    }
}

pub(super) fn lower(
    layout: Layout,
    reconcile: c::FunctionId,
    finish: c::FunctionId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let Layout {
        element,
        row,
        row_id,
        parent,
        editing,
    } = layout;
    let list = c::Type::Record(element);
    let candidate = c::Type::OptionalRecord(element);
    let rows = c::Type::External(c::ExternalType::DetachedVector { element: row });
    let task = c::Type::External(c::ExternalType::Record {
        record: row,
        access: RO,
    });
    let editing_ty = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: parent,
        field: editing,
    });
    let edited = c::Type::External(c::ExternalType::U32Observation {
        record: parent,
        field: editing,
    });
    let id = c::Type::External(c::ExternalType::U32Observation {
        record: row,
        field: row_id,
    });
    let bound = effects.add(
        "render_row_bound",
        c::ExternalEffect::DetachedU32BelowLength { element: row },
        &[rows, U32],
        c::Type::Bool,
    );
    let index = effects.add(
        "render_row_index",
        c::ExternalEffect::DetachedU32Record { element: row },
        &[rows, U32],
        task,
    );
    let empty = effects.add(
        "render_editing_none",
        c::ExternalEffect::IsNullOptionalU32 {
            record: parent,
            field: editing,
        },
        &[editing_ty],
        c::Type::Bool,
    );
    let payload = effects.add(
        "render_editing_id",
        c::ExternalEffect::ReadOptionalU32Payload {
            record: parent,
            field: editing,
        },
        &[editing_ty],
        edited,
    );
    let get_id = effects.add(
        "render_row_id",
        c::ExternalEffect::ReadU32Field {
            record: row,
            field: row_id,
            access: RO,
        },
        &[task],
        id,
    );
    let same = effects.add(
        "render_editing_match",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[edited, id],
        c::Type::Bool,
    );
    let initial = [list, candidate, rows, editing_ty];
    let cursor = [list, candidate, rows, editing_ty, U32];
    let with_row = [list, candidate, rows, editing_ty, U32, task];
    let params = |start, types: &[c::Type]| {
        types
            .iter()
            .enumerate()
            .map(|(index, &ty)| (c::ValueId(start + index), ty))
            .collect()
    };
    let call = |id, function, arguments: &[usize]| {
        instruction(
            id,
            c::Operation::Call {
                function,
                arguments: arguments.iter().copied().map(c::ValueId).collect(),
            },
        )
    };
    c::Function {
        parameters: initial.to_vec(),
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: params(0, &initial),
                instructions: vec![word(4, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2, 3, 4])),
            },
            c::Block {
                parameters: params(5, &cursor),
                instructions: vec![host(10, bound, &[7, 9])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(10),
                    yes: edge(2, &[5, 6, 7, 8, 9]),
                    no: edge(6, &[6]),
                },
            },
            c::Block {
                parameters: params(11, &cursor),
                instructions: vec![host(16, index, &[13, 15]), host(17, empty, &[14])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(17),
                    yes: edge(3, &[11, 12, 13, 14, 15, 16]),
                    no: edge(4, &[11, 12, 13, 14, 15, 16]),
                },
            },
            c::Block {
                parameters: params(18, &with_row),
                instructions: vec![instruction(
                    24,
                    c::Operation::Literal(c::Value::Bool(false)),
                )],
                terminator: c::Terminator::Jump(edge(5, &[18, 19, 20, 21, 22, 23, 24])),
            },
            c::Block {
                parameters: params(25, &with_row),
                instructions: vec![
                    host(31, payload, &[28]),
                    host(32, get_id, &[30]),
                    host(33, same, &[31, 32]),
                ],
                terminator: c::Terminator::Jump(edge(5, &[25, 26, 27, 28, 29, 30, 33])),
            },
            c::Block {
                parameters: params(
                    34,
                    &[list, candidate, rows, editing_ty, U32, task, c::Type::Bool],
                ),
                instructions: vec![
                    call(41, reconcile, &[34, 39, 40, 35]),
                    word(42, 1),
                    instruction(
                        43,
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: c::ValueId(38),
                            right: c::ValueId(42),
                        },
                    ),
                ],
                terminator: c::Terminator::Jump(edge(1, &[34, 41, 36, 37, 43])),
            },
            c::Block {
                parameters: params(44, &[candidate]),
                instructions: vec![call(45, finish, &[44])],
                terminator: c::Terminator::Return(c::ValueId(45)),
            },
        ],
    }
}

#[cfg(test)]
mod tests;
