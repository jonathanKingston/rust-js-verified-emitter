//! Core lowering for a conditional checked save followed by a live consumer.
use super::{Effects, RO, edge, host, instruction};
use crate::{
    llbc_host_capabilities::apply::Sites, llbc_unit::LoweredLlbc,
    scalar_core::vectors::bounded_map::live_snapshot::LiveSnapshot,
};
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

#[allow(dead_code)] // The external event plan calls the checked compound body.
pub(super) fn append(
    sites: &Sites,
    source: &LiveSnapshot<'_>,
    parent: c::RecordId,
    renderer: c::FunctionId,
    unit: &mut LoweredLlbc<'_>,
) -> super::Result<c::FunctionId> {
    let roles = source.roles();
    if sites.write.producer != source.declaration().def_id
        || sites.write.nominal != roles.snapshot
        || sites.render_model.field != sites.save_model.field
    {
        return Err("conditional save requires the checked original snapshot producer".into());
    }
    let records = &unit.records;
    let layout = super::snapshot::Layout::from_source(source, &records.ids)?;
    let host = records
        .host_signatures
        .get(&sites.write.host)
        .ok_or("conditional save needs its original authorized checked write")?;
    if host.parameters != [c::Type::Str, c::Type::Record(layout.snapshot)]
        || host.result != c::Type::Unit
    {
        return Err("conditional save checked write signature mismatch".into());
    }
    let apply = c::FunctionId(unit.functions.len());
    let save = c::FunctionId(apply.0 + 1);
    let abi = unit
        .targets
        .external
        .as_mut()
        .ok_or("conditional save needs an enclosing external root")?;
    let mut effects = Effects {
        function: apply,
        capabilities: &mut unit.capabilities,
        abi,
    };
    let apply_body = lower(sites, parent, layout.model, save, renderer, &mut effects);
    effects.function = save;
    let save_body = super::snapshot::lower(
        layout,
        &sites.key,
        roles.version_value,
        host.capability,
        &mut effects,
    );
    unit.functions.extend([apply_body, save_body]);
    Ok(apply)
}

#[cfg(test)]
mod tests;
