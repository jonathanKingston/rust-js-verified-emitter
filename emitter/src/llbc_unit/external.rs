//! Lower the exact witnessed external collection loop as ordered Core effects.
use super::Result;
use crate::{
    external_core::{self, DrainLayout, Effects, call, edge, host, instruction, word},
    scalar_core::{RecordContext, vectors::external_remove::Witness},
};
use core_ir as c;

mod apply;
mod fixed;
use crate::{
    llbc as l,
    scalar_core::{CallSignature, vectors::external_remove},
};
use std::collections::BTreeMap;

pub(super) enum Removal {
    Drain(Box<Witness>),
    Ordered(external_remove::fixed::Plan),
}

impl Removal {
    pub(super) fn check<'s>(
        source: &'s l::Source,
        d: &'s l::Declaration,
        records: &RecordContext<'s>,
    ) -> Result<Self> {
        if external_remove::fixed::candidate(d) {
            external_remove::fixed::check(source, d, records).map(Self::Ordered)
        } else {
            external_remove::check(source, d, records)
                .map(Box::new)
                .map(Self::Drain)
        }
    }
    pub(super) fn record(&self) -> l::Id {
        match self {
            Self::Drain(w) => w.record,
            Self::Ordered(p) => p.record,
        }
    }
    pub(super) fn callees(&self) -> impl Iterator<Item = l::Id> + '_ {
        let plan = match self {
            Self::Drain(_) => None,
            Self::Ordered(p) => Some(p),
        };
        plan.into_iter().flat_map(|p| p.callees())
    }
    pub(super) fn hosts(&self) -> Vec<l::Id> {
        match self {
            Self::Drain(w) => vec![w.host],
            Self::Ordered(p) => p.steps.iter().map(|step| step.host).collect(),
        }
    }
}
mod change_click;
mod dispatch;
mod edits;
mod event_source;
use crate::external_core::indexed_removal;
#[cfg(test)]
pub(super) use event_source::replay_test::emit as emit_replay;
mod model_append;
use crate::external_core::model_edit;
mod owned_args;
mod reconcile;
mod render;
pub(crate) use render::aeneas::append as append_aeneas_renderer;
mod revised_renderer;
pub(super) use revised_renderer::Renderer;
mod render_header;
mod render_rows;
#[cfg(test)]
mod revised_todo_callbacks;
pub(super) mod route;
mod row_update;
mod set_all;
mod snapshot;
mod submit;
mod view;
mod writer;

pub(super) use crate::external_core::U32;
pub(super) use event_source::arms::registered::Registered;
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

fn root_record(witness: &Removal, records: &RecordContext<'_>) -> Result<c::RecordId> {
    records
        .ids
        .get(&witness.record())
        .copied()
        .ok_or_else(|| "external ABI root nominal is missing from the shared layout table".into())
}

pub(super) fn root_type(witness: &Removal, records: &RecordContext<'_>) -> Result<c::Type> {
    root_record(witness, records).map(external_core::drain_root_type)
}

pub(super) fn lower(
    witness: &Removal,
    id: c::FunctionId,
    records: &RecordContext<'_>,
    calls: &BTreeMap<l::Id, CallSignature>,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> Result<c::Function> {
    let root = root_record(witness, records)?;
    let witness = match witness {
        Removal::Ordered(plan) => return fixed::lower(plan, id, records, calls, caps, abi),
        Removal::Drain(witness) => witness,
    };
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
