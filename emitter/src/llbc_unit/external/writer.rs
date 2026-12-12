//! Specialize a private readonly writer at its single witnessed snapshot
//! borrow. Keep the original control flow, lookup, encoder, Result arms and
//! all host calls. The live reference never enters the owned encoder.
use super::{Effects, Result, l};
use crate::{
    external_core::{RO, snapshot},
    llbc_unit::LoweredLlbc,
    scalar_core::{CallSignature, vectors::bounded_map::live_snapshot::LiveSnapshot},
};
use core_ir::{self as c, Operation as Op, Type};

const ERROR: &str = "live writer needs one direct shared loan into its checked producer";

fn specialize(
    mut body: c::Function,
    model: c::RecordId,
    producer: c::FunctionId,
    live: c::FunctionId,
) -> Result<c::Function> {
    let original = Type::RecordRef {
        record: model,
        access: RO,
    };
    let external = Type::External(c::ExternalType::Record {
        record: model,
        access: RO,
    });
    if body.parameters != [original] || body.result != Type::Unit {
        return Err(ERROR.into());
    }
    body.parameters[0] = external;
    let mut replaced = false;
    for block in &mut body.blocks {
        let mut parent = None;
        for (id, ty) in &mut block.parameters {
            if *ty == original {
                if parent.replace(*id).is_some() {
                    return Err(ERROR.into());
                }
                *ty = external;
            }
        }
        let Some(parent) = parent else { continue };
        let steps = &mut block.instructions;
        if let Some(i) = steps
            .iter()
            .position(|s| matches!(s.operation, Op::RecordShare(v) if v==parent))
        {
            let value = steps[i].result;
            let Some(c::Instruction {
                operation:
                    Op::Call {
                        function,
                        arguments,
                    },
                ..
            }) = steps.get_mut(i + 1)
            else {
                return Err(ERROR.into());
            };
            if replaced || *function != producer || arguments.as_slice() != [value] {
                return Err(ERROR.into());
            }
            *function = live;
            arguments[0] = parent;
            steps.remove(i);
            replaced = true;
        }
    }
    // The final Core validator also rejects any residual use of the
    // removed loan or any edge that would mix owned and live values.
    if !replaced
        || body.blocks.iter().flat_map(|b| &b.instructions).any(|s| {
            matches!(s.operation,
        Op::Call {function,..} if function==producer)
        })
    {
        return Err(ERROR.into());
    }
    Ok(body)
}

pub(super) fn append(
    writer: l::Id,
    model: c::RecordId,
    source: &LiveSnapshot<'_>,
    unit: &mut LoweredLlbc<'_>,
) -> Result<CallSignature> {
    let layout = snapshot::Layout::from_source(source, &unit.records.ids)?;
    let producer = unit.calls.get(&source.declaration().def_id).ok_or(ERROR)?;
    let owned = unit.calls.get(&writer).ok_or(ERROR)?;
    if layout.model != model
        || producer.result != Type::Record(layout.snapshot)
        || producer.parameters
            != [Type::RecordRef {
                record: model,
                access: RO,
            }]
    {
        return Err(ERROR.into());
    }
    let live = c::FunctionId(unit.functions.len());
    let body = specialize(
        unit.functions.get(owned.function.0).ok_or(ERROR)?.clone(),
        model,
        producer.function,
        live,
    )?;
    let mut effects = Effects {
        function: live,
        capabilities: &mut unit.capabilities,
        abi: unit.targets.external.as_mut().ok_or(ERROR)?,
    };
    unit.functions.push(snapshot::owned(
        layout,
        source.roles().version_value,
        &mut effects,
    ));
    let role = CallSignature {
        function: c::FunctionId(unit.functions.len()),
        parameters: body.parameters.clone(),
        result: body.result,
    };
    unit.functions.push(body);
    Ok(role)
}

#[cfg(test)]
mod tests;
