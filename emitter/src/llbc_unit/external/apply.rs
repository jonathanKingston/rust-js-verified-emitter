//! Core lowering for a conditional checked save followed by a live consumer.
use super::{Effects, RO, edge, host, instruction};
use crate::llbc_host_capabilities::apply::Sites;
use core_ir as c;

fn lower(
    sites: &Sites,
    parent: c::RecordId,
    model: c::RecordId,
    save: c::FunctionId,
    render: c::FunctionId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let model_field = sites.render_model.field;
    let option_field = sites.render_editing.field;
    let app = c::Type::External(c::ExternalType::Record {
        record: parent,
        access: RO,
    });
    let model = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RO,
    });
    let option = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: parent,
        field: option_field,
    });
    let capture_model = effects.add(
        "capture_consumer_model",
        c::ExternalEffect::CaptureRecord {
            record: parent,
            field: model_field,
            parent_access: RO,
            access: RO,
        },
        &[app],
        model,
    );
    let capture_option = effects.add(
        "capture_consumer_optional",
        c::ExternalEffect::ReadOptionalU32Field {
            record: parent,
            field: option_field,
            access: RO,
        },
        &[app],
        option,
    );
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
        parameters: vec![app, c::Type::Bool],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), app), (c::ValueId(1), c::Type::Bool)],
                instructions: vec![],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(1),
                    yes: edge(1, &[0]),
                    no: edge(2, &[0]),
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(2), app)],
                instructions: vec![host(3, capture_model, &[2]), call(4, save, &[3])],
                terminator: c::Terminator::Jump(edge(2, &[2])),
            },
            c::Block {
                parameters: vec![(c::ValueId(5), app)],
                instructions: vec![
                    host(6, capture_model, &[5]),
                    host(7, capture_option, &[5]),
                    call(8, render, &[6, 7]),
                ],
                terminator: c::Terminator::Return(c::ValueId(8)),
            },
        ],
    }
}

#[cfg(test)]
mod tests;
