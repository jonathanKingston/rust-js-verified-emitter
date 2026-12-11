//! Lower the exact witnessed external collection loop as ordered Core effects.
use super::Result;
use crate::{
    external_core::{self, DrainLayout, Effects},
    scalar_core::{RecordContext, vectors::external_remove::Witness},
};
use core_ir as c;

mod apply;
mod change_click;
mod dispatch;
mod edits;
mod event_source;
mod indexed_removal;
mod model_append;
mod model_edit;
mod owned_args;
mod reconcile;
mod render;
mod render_header;
mod render_rows;
mod route;
mod row_update;
mod set_all;
mod snapshot;
mod submit;
mod view;

pub(super) use event_source::check as check_event;

const RW: c::RecordAccess = c::RecordAccess::ReadWrite;
const RO: c::RecordAccess = c::RecordAccess::ReadOnly;

pub(super) const U32: c::Type = c::Type::UInt(c::UInt::U32);

fn instruction(id: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(id),
        operation,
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

fn edge(target: usize, arguments: &[usize]) -> c::Edge {
    c::Edge {
        target: c::BlockId(target),
        arguments: arguments.iter().copied().map(c::ValueId).collect(),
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

fn call(id: usize, function: c::FunctionId, arguments: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::Call {
            function,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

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
