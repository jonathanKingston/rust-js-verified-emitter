//! Live snapshot traversal and detached host payload in shared Core.
use super::{Effects, RO, U32, edge, host, instruction, word};
use core_ir as c;

pub(crate) struct Layout {
    pub model: c::RecordId,
    pub row: c::RecordId,
    pub saved_row: c::RecordId,
    pub snapshot: c::RecordId,
    pub vector_field: usize,
    pub id_field: usize,
    pub done_field: usize,
    pub title_field: usize,
    pub next_id_field: usize,
}

pub(crate) fn lower(
    layout: Layout,
    key: &str,
    version: u32,
    checked_host: c::HostCapabilityId,
    effects: &mut Effects<'_>,
) -> c::Function {
    traverse(layout, version, Some((key, checked_host)), effects)
}

/// The Rust consumer needs an owned record. The live reads, their failure
/// order and the checked cursor are shared with the detached host path.
pub(crate) fn owned(layout: Layout, version: u32, effects: &mut Effects<'_>) -> c::Function {
    traverse(layout, version, None, effects)
}

fn traverse(
    layout: Layout,
    version: u32,
    write: Option<(&str, c::HostCapabilityId)>,
    effects: &mut Effects<'_>,
) -> c::Function {
    let Layout {
        model,
        row,
        saved_row,
        snapshot,
        vector_field,
        id_field,
        done_field,
        title_field,
        next_id_field,
    } = layout;
    let model_ref = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RO,
    });
    let row_ref = c::Type::External(c::ExternalType::Record {
        record: row,
        access: RO,
    });
    let live = c::Type::External(c::ExternalType::Vector {
        element: row,
        access: RO,
    });
    let saved = c::Type::External(c::ExternalType::DetachedVector { element: saved_row });
    let empty = effects.add(
        "empty_snapshot",
        c::ExternalEffect::EmptyDetachedVector { element: saved_row },
        &[],
        saved,
    );
    let capture = effects.add(
        "snapshot_input",
        c::ExternalEffect::CaptureVector {
            record: model,
            field: vector_field,
            access: RO,
        },
        &[model_ref],
        live,
    );
    // The source witness proves a checked u32 cursor widened for the
    // Rust index. Its legacy JS operations use that exact Number.
    let below_length = effects.add(
        "snapshot_loop_test",
        c::ExternalEffect::IndexU32BelowLength { element: row },
        &[live, U32],
        c::Type::Bool,
    );
    let index = effects.add(
        "snapshot_index",
        c::ExternalEffect::IndexU32Record {
            element: row,
            access: RO,
        },
        &[live, U32],
        row_ref,
    );
    let mut read_word = |name, record, field, from| {
        let ty = c::Type::External(c::ExternalType::U32Observation { record, field });
        let call = effects.add(
            name,
            c::ExternalEffect::ReadU32Field {
                record,
                field,
                access: RO,
            },
            &[from],
            ty,
        );
        (call, ty)
    };
    let (id, id_ty) = read_word("snapshot_id", row, id_field, row_ref);
    let (next_id, next_id_ty) = read_word("snapshot_next_id", model, next_id_field, model_ref);
    let mut read_data = |name, field| {
        let ty = c::Type::External(c::ExternalType::DataObservation { record: row, field });
        let call = effects.add(
            name,
            c::ExternalEffect::ReadDataField {
                record: row,
                field,
                access: RO,
            },
            &[row_ref],
            ty,
        );
        (call, ty)
    };
    let (done, done_ty) = read_data("snapshot_done", done_field);
    let (title, title_ty) = read_data("snapshot_title", title_field);
    let append = effects.add(
        "snapshot_append",
        c::ExternalEffect::AppendRecord { element: saved_row },
        &[saved, id_ty, done_ty, title_ty],
        c::Type::Unit,
    );
    let mut finish = vec![word(21, version), host(22, next_id, &[19])];
    let result = if let Some((key, checked_host)) = write {
        let publish = effects.add(
            "snapshot_publish",
            c::ExternalEffect::CallDetachedRecord {
                record: snapshot,
                checked_host,
            },
            &[c::Type::Str, U32, next_id_ty, saved],
            c::Type::Unit,
        );
        finish.push(instruction(
            23,
            c::Operation::Literal(c::Value::Str(key.into())),
        ));
        finish.push(host(24, publish, &[23, 21, 22, 20]));
        c::Type::Unit
    } else {
        let pack = effects.add(
            "snapshot_own",
            c::ExternalEffect::OwnDetachedRecord { record: snapshot },
            &[U32, next_id_ty, saved],
            c::Type::Record(snapshot),
        );
        finish.push(host(24, pack, &[21, 22, 20]));
        c::Type::Record(snapshot)
    };
    c::Function {
        parameters: vec![model_ref],
        result,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), model_ref)],
                instructions: vec![host(1, empty, &[]), word(2, 0)],
                terminator: c::Terminator::Jump(edge(1, &[0, 1, 2])),
            },
            c::Block {
                parameters: vec![
                    (c::ValueId(3), model_ref),
                    (c::ValueId(4), saved),
                    (c::ValueId(5), U32),
                ],
                instructions: vec![host(6, capture, &[3]), host(7, below_length, &[6, 5])],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(7),
                    yes: edge(2, &[3, 4, 5]),
                    no: edge(3, &[3, 4]),
                },
            },
            c::Block {
                parameters: vec![
                    (c::ValueId(8), model_ref),
                    (c::ValueId(9), saved),
                    (c::ValueId(10), U32),
                ],
                instructions: vec![
                    host(11, capture, &[8]),
                    host(12, index, &[11, 10]),
                    host(13, id, &[12]),
                    host(14, done, &[12]),
                    host(15, title, &[12]),
                    host(16, append, &[9, 13, 14, 15]),
                    word(17, 1),
                    instruction(
                        18,
                        c::Operation::Binary {
                            ty: c::UInt::U32,
                            op: c::Arithmetic::Add,
                            overflow: c::Overflow::Checked,
                            left: c::ValueId(10),
                            right: c::ValueId(17),
                        },
                    ),
                ],
                terminator: c::Terminator::Jump(edge(1, &[8, 9, 18])),
            },
            c::Block {
                parameters: vec![(c::ValueId(19), model_ref), (c::ValueId(20), saved)],
                instructions: finish,
                terminator: c::Terminator::Return(c::ValueId(24)),
            },
        ],
    }
}
