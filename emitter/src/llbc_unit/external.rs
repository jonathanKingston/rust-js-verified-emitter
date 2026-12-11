//! Lower the exact witnessed external collection loop as ordered Core effects.
use super::Result;
use crate::scalar_core::{RecordContext, vectors::external_remove::Witness};
use core_ir as c;

#[cfg(test)]
mod apply;
#[cfg(test)]
mod change_click;
#[cfg(test)]
mod dispatch;
#[cfg(test)]
mod edits;
#[cfg(test)]
mod event_source;
#[cfg(test)]
mod indexed_removal;
#[cfg(test)]
mod model_append;
#[cfg(test)]
mod owned_args;
#[cfg(test)]
mod reconcile;
#[cfg(test)]
mod render;
#[cfg(test)]
mod render_header;
#[cfg(test)]
mod render_rows;
#[cfg(test)]
mod route;
#[cfg(test)]
mod row_update;
#[cfg(test)]
mod set_all;
#[cfg(test)]
mod snapshot;
#[cfg(test)]
mod submit;
#[cfg(test)]
mod view;

const RW: c::RecordAccess = c::RecordAccess::ReadWrite;
const RO: c::RecordAccess = c::RecordAccess::ReadOnly;

struct Effects<'a> {
    function: c::FunctionId,
    capabilities: &'a mut Vec<c::HostCapability>,
    abi: &'a mut c::ExternalAbi,
}

impl Effects<'_> {
    fn add(
        &mut self,
        name: &str,
        effect: c::ExternalEffect,
        parameters: &[c::Type],
        result: c::Type,
    ) -> c::HostCapabilityId {
        let id = c::HostCapabilityId(self.capabilities.len());
        self.capabilities.push(c::HostCapability {
            name: format!("@external/{}/{name}", self.function.0),
            parameters: parameters.to_vec(),
            result,
        });
        self.abi
            .capabilities
            .push(c::ExternalCapability { id, effect });
        id
    }
}

#[cfg(test)]
const U32: c::Type = c::Type::UInt(c::UInt::U32);

#[cfg(test)]
fn instruction(id: usize, operation: c::Operation) -> c::Instruction {
    c::Instruction {
        result: c::ValueId(id),
        operation,
    }
}

#[cfg(test)]
fn host(id: usize, capability: c::HostCapabilityId, arguments: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::HostCall {
            capability,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

#[cfg(test)]
fn edge(target: usize, arguments: &[usize]) -> c::Edge {
    c::Edge {
        target: c::BlockId(target),
        arguments: arguments.iter().copied().map(c::ValueId).collect(),
    }
}

#[cfg(test)]
fn word(id: usize, value: u32) -> c::Instruction {
    instruction(
        id,
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: value.into(),
        }),
    )
}

#[cfg(test)]
fn call(id: usize, function: c::FunctionId, arguments: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::Call {
            function,
            arguments: arguments.iter().copied().map(c::ValueId).collect(),
        },
    )
}

#[cfg(test)]
fn text(id: usize, value: &str) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Str(value.into())))
}

#[cfg(test)]
fn params(start: usize, types: &[c::Type]) -> Vec<(c::ValueId, c::Type)> {
    types
        .iter()
        .enumerate()
        .map(|(i, &ty)| (c::ValueId(start + i), ty))
        .collect()
}

pub(super) fn root_type(witness: &Witness, records: &RecordContext<'_>) -> Result<c::Type> {
    let &record = records
        .ids
        .get(&witness.record)
        .ok_or("external ABI root nominal is missing from the shared layout table")?;
    Ok(c::Type::External(c::ExternalType::Record {
        record,
        access: RW,
    }))
}

pub(super) fn lower(
    witness: &Witness,
    id: c::FunctionId,
    records: &RecordContext<'_>,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> Result<c::Function> {
    let input = root_type(witness, records)?;
    let c::Type::External(c::ExternalType::Record { record, .. }) = input else {
        unreachable!("external root type")
    };
    let &element = records
        .ids
        .get(&witness.element)
        .ok_or("external ABI Vec element nominal is missing from the shared layout table")?;
    let host = records
        .host_signatures
        .get(&witness.host)
        .ok_or("external ABI requires the original authorized checked host")?;
    let row = c::Type::External(c::ExternalType::Record {
        record: element,
        access: RO,
    });
    let vector = |access| c::Type::External(c::ExternalType::Vector { element, access });
    let capture = |access| c::ExternalEffect::CaptureVector {
        record,
        field: witness.field,
        access,
    };
    abi.roots.push(id);
    let mut effects = Effects {
        function: id,
        capabilities: caps,
        abi,
    };
    let capture_read = effects.add("read", capture(RO), &[input], vector(RO));
    let positive = effects.add(
        "nonempty",
        c::ExternalEffect::LengthPositive { element },
        &[vector(RO)],
        c::Type::Bool,
    );
    let capture_write = effects.add("write", capture(RW), &[input], vector(RW));
    let remove = effects.add(
        "remove_first",
        c::ExternalEffect::RemoveFirst { element },
        &[vector(RW)],
        row,
    );
    let invoke = effects.add(
        "invoke",
        c::ExternalEffect::CallU32Field {
            record: element,
            field: witness.scalar_field,
            checked_host: host.capability,
        },
        &[row],
        c::Type::Unit,
    );
    let observe = |result, capability, argument| c::Instruction {
        result: c::ValueId(result),
        operation: c::Operation::HostCall {
            capability,
            arguments: vec![c::ValueId(argument)],
        },
    };
    Ok(c::Function {
        parameters: vec![input],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), input)],
                instructions: vec![observe(1, capture_read, 0), observe(2, positive, 1)],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(2),
                    yes: c::Edge {
                        target: c::BlockId(1),
                        arguments: vec![c::ValueId(0)],
                    },
                    no: c::Edge {
                        target: c::BlockId(2),
                        arguments: vec![],
                    },
                },
            },
            c::Block {
                parameters: vec![(c::ValueId(3), input)],
                instructions: vec![
                    observe(4, capture_write, 3),
                    observe(5, remove, 4),
                    observe(6, invoke, 5),
                ],
                terminator: c::Terminator::Jump(c::Edge {
                    target: c::BlockId(0),
                    arguments: vec![c::ValueId(3)],
                }),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![c::Instruction {
                    result: c::ValueId(7),
                    operation: c::Operation::Literal(c::Value::Unit),
                }],
                terminator: c::Terminator::Return(c::ValueId(7)),
            },
        ],
    })
}
