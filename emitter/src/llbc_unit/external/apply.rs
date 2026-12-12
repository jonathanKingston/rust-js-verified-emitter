//! Core lowering for a conditional checked save followed by a live consumer.
use super::Effects;
use crate::{
    external_core::{ApplyLayout, lower_live_apply, snapshot},
    llbc_host_capabilities::apply::Sites,
    llbc_unit::LoweredLlbc,
    scalar_core::vectors::bounded_map::live_snapshot::LiveSnapshot,
};
use core_ir as c;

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
    let layout = snapshot::Layout::from_source(source, &records.ids)?;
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
    let apply_layout = ApplyLayout {
        app: parent,
        model: layout.model,
        model_field: sites.render_model.field,
        editing_field: sites.render_editing.field,
    };
    let apply_body = lower_live_apply(&apply_layout, save, renderer, &mut effects);
    effects.function = save;
    let save_body = snapshot::lower(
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
pub(super) mod tests;
