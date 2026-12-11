//! Reconcile one row against the original live DOM cursor.
use super::{Effects, RO, U32, call, edge, host, instruction, params};
use core_ir as c;

pub(super) struct Layout {
    pub(super) element: c::RecordId,
    pub(super) row: c::RecordId,
    pub(super) id: usize,
}

pub(super) struct Calls {
    pub(super) new_row: c::FunctionId,
    pub(super) update: c::FunctionId,
    pub(super) item_id: c::FunctionId,
    pub(super) append: c::FunctionId,
    pub(super) insert_before: c::FunctionId,
    pub(super) next: c::FunctionId,
    pub(super) remove: c::FunctionId,
}

pub(super) fn lower(layout: Layout, calls: Calls, effects: &mut Effects<'_>) -> c::Function {
    let Layout {
        element: element_id,
        row,
        id: id_field,
    } = layout;
    let element = c::Type::Record(element_id);
    let candidate = c::Type::OptionalRecord(element_id);
    let task = c::Type::External(c::ExternalType::Record {
        record: row,
        access: RO,
    });
    let id = c::Type::External(c::ExternalType::U32Observation {
        record: row,
        field: id_field,
    });
    let editing = c::Type::Bool;
    let read = effects.add(
        "reconcile_id",
        c::ExternalEffect::ReadU32Field {
            record: row,
            field: id_field,
            access: RO,
        },
        &[task],
        id,
    );
    let less = c::ExternalEffect::CompareObservedU32 {
        op: c::Comparison::Less,
    };
    let earlier_node = effects.add("node_before_task", less, &[U32, id], c::Type::Bool);
    let earlier_task = effects.add("task_before_node", less, &[id, U32], c::Type::Bool);

    let initial = [element, task, editing, candidate];
    let none = [element, task, editing];
    let some = [element, element, task, editing];
    let number = [element, element, task, editing, U32];
    c::Function {
        parameters: initial.to_vec(),
        result: candidate,
        blocks: vec![
            c::Block {
                parameters: params(0, &initial),
                instructions: vec![],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(3),
                    some: edge(2, &[0, 1, 2]),
                    none: edge(1, &[0, 1, 2]),
                },
            },
            c::Block {
                parameters: params(4, &none),
                instructions: vec![
                    host(7, read, &[5]),
                    call(8, calls.new_row, &[7]),
                    call(9, calls.append, &[4, 8]),
                    call(10, calls.update, &[8, 5, 6]),
                    instruction(11, c::Operation::OptionalRecordNone(element_id)),
                ],
                terminator: c::Terminator::Return(c::ValueId(11)),
            },
            c::Block {
                parameters: params(12, &some),
                instructions: vec![
                    call(16, calls.item_id, &[12]),
                    host(17, read, &[14]),
                    host(18, earlier_node, &[16, 17]),
                ],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(18),
                    yes: edge(3, &[12, 13, 14, 15]),
                    no: edge(4, &[12, 13, 14, 15, 16]),
                },
            },
            c::Block {
                parameters: params(19, &some),
                instructions: vec![call(23, calls.next, &[19]), call(24, calls.remove, &[19])],
                terminator: c::Terminator::Jump(edge(0, &[20, 21, 22, 23])),
            },
            c::Block {
                parameters: params(25, &number),
                instructions: vec![host(30, read, &[27]), host(31, earlier_task, &[30, 29])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(31),
                    yes: edge(5, &[25, 26, 27, 28]),
                    no: edge(6, &[25, 26, 27, 28]),
                },
            },
            c::Block {
                parameters: params(32, &some),
                instructions: vec![
                    host(36, read, &[34]),
                    call(37, calls.new_row, &[36]),
                    call(38, calls.insert_before, &[33, 37, 32]),
                    call(39, calls.update, &[37, 34, 35]),
                    instruction(40, c::Operation::OptionalRecordSome(c::ValueId(32))),
                ],
                terminator: c::Terminator::Return(c::ValueId(40)),
            },
            c::Block {
                parameters: params(41, &some),
                instructions: vec![
                    call(45, calls.update, &[41, 43, 44]),
                    call(46, calls.next, &[41]),
                ],
                terminator: c::Terminator::Return(c::ValueId(46)),
            },
        ],
    }
}

#[cfg(test)]
mod tests;
