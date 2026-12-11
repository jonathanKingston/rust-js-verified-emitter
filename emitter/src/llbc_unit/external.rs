//! Lower the exact witnessed external collection loop as ordered Core effects.
use super::Result;
use crate::{
    external_core::{self, DrainLayout, Effects, call, edge, host, instruction, word},
    scalar_core::{RecordContext, vectors::external_remove::Witness},
};
use core_ir as c;

mod apply;
mod change_click;
mod dispatch;
mod edits;
mod event_source;
use crate::external_core::indexed_removal;
mod model_append;
use crate::external_core::model_edit;
mod owned_args;
mod reconcile;
mod render;
pub(crate) use render::aeneas::append as append_aeneas_renderer;
mod render_header;
mod render_rows;
mod route;
mod row_update;
mod set_all;
mod snapshot;
mod submit;
mod view;

pub(super) use crate::external_core::U32;
pub(super) use event_source::check as check_event;
pub(crate) use event_source::{
    ChangeSetAllSite, LiveClickSite, append_change, append_double_click, append_finish_keyboard,
    append_submit, check_change_set_all_site, check_click_site,
};
pub(crate) use event_source::{LinkedHashChange, LiveHashChangeSite, check_hash_change_site};

const RW: c::RecordAccess = c::RecordAccess::ReadWrite;
const RO: c::RecordAccess = c::RecordAccess::ReadOnly;

fn text(id: usize, value: &str) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Str(value.into())))
}

fn params(start: usize, types: &[c::Type]) -> Vec<(c::ValueId, c::Type)> {
    types
        .iter()
        .enumerate()
        .map(|(i, &ty)| (c::ValueId(start + i), ty))
        .collect()
}

fn root_record(witness: &Witness, records: &RecordContext<'_>) -> Result<c::RecordId> {
    records
        .ids
        .get(&witness.record)
        .copied()
        .ok_or_else(|| "external ABI root nominal is missing from the shared layout table".into())
}

pub(super) fn root_type(witness: &Witness, records: &RecordContext<'_>) -> Result<c::Type> {
    root_record(witness, records).map(external_core::drain_root_type)
}

pub(super) fn lower(
    witness: &Witness,
    id: c::FunctionId,
    records: &RecordContext<'_>,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> Result<c::Function> {
    let root = root_record(witness, records)?;
    let &element = records
        .ids
        .get(&witness.element)
        .ok_or("external ABI Vec element nominal is missing from the shared layout table")?;
    let host = records
        .host_signatures
        .get(&witness.host)
        .ok_or("external ABI requires the original authorized checked host")?;
    Ok(external_core::lower_drain_root(
        DrainLayout {
            root,
            vector_field: witness.field,
            element,
            host_field: witness.scalar_field,
        },
        host.capability,
        id,
        caps,
        abi,
    ))
}
