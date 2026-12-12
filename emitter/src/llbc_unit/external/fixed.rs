//! A fixed sequence has no length guard outside RemoveFirst. Unroll only
//! source calls the witness actually observed, retaining their effect order.
use super::*;
use crate::{
    llbc::Id,
    scalar_core::{CallSignature, vectors::external_remove::fixed::Plan},
};
use std::collections::BTreeMap;

pub(super) fn lower(
    plan: &Plan,
    id: c::FunctionId,
    records: &RecordContext<'_>,
    calls: &BTreeMap<Id, CallSignature>,
    caps: &mut Vec<c::HostCapability>,
    abi: &mut c::ExternalAbi,
) -> Result<c::Function> {
    let root = *records
        .ids
        .get(&plan.record)
        .ok_or("missing ordered removal root")?;
    let input = external_core::drain_root_type(root);
    let private = |target| {
        calls
            .get(&target)
            .map(|c| c.function)
            .ok_or("missing ordered removal callee")
    };
    abi.roots.push(id);
    let mut effects = Effects {
        function: id,
        capabilities: caps,
        abi,
    };
    let mut body = vec![
        text(1, &plan.selector),
        call(2, private(plan.lookup)?, &[1]),
    ];
    for (position, step) in plan.steps.iter().enumerate() {
        let element = *records
            .ids
            .get(&step.element)
            .ok_or("missing ordered removal element")?;
        let checked = records
            .host_signatures
            .get(&step.host)
            .ok_or("missing ordered removal host")?;
        let vector = c::Type::External(c::ExternalType::Vector {
            element,
            access: RW,
        });
        let row = c::Type::External(c::ExternalType::Record {
            record: element,
            access: RO,
        });
        let raw = c::Type::External(c::ExternalType::U32Observation {
            record: element,
            field: step.element_field,
        });
        let capture = effects.add(
            &format!("capture_{position}"),
            c::ExternalEffect::CaptureVector {
                record: root,
                field: step.field,
                access: RW,
            },
            &[input],
            vector,
        );
        let remove = effects.add(
            &format!("remove_{position}"),
            c::ExternalEffect::RemoveFirst { element },
            &[vector],
            row,
        );
        let observe = effects.add(
            &format!("observe_{position}"),
            c::ExternalEffect::ReadU32Field {
                record: element,
                field: step.element_field,
                access: RO,
            },
            &[row],
            raw,
        );
        let invoke = effects.add(
            &format!("invoke_{position}"),
            c::ExternalEffect::CallObservedPrimitive {
                checked_host: checked.capability,
            },
            &[U32, c::Type::Str, raw],
            checked.result,
        );
        let start = body.len() + 1;
        body.push(host(start, capture, &[0]));
        body.push(host(start + 1, remove, &[start]));
        let receiver = if let Some(factory) = step.receiver {
            body.push(call(start + 2, private(factory)?, &[]));
            start + 2
        } else {
            2
        };
        let next = body.len() + 1;
        body.push(text(next, &step.text));
        body.push(instruction(
            next + 1,
            c::Operation::RecordField {
                record: c::ValueId(receiver),
                field: step.receiver_field,
            },
        ));
        body.push(host(next + 2, observe, &[start + 1]));
        body.push(host(next + 3, invoke, &[next + 1, next, next + 2]));
        body.push(call(next + 4, private(step.consume)?, &[next + 3]));
    }
    let result = c::ValueId(body.len() + 1);
    body.push(instruction(result.0, c::Operation::Literal(c::Value::Unit)));
    Ok(c::Function {
        parameters: vec![input],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), input)],
            instructions: body,
            terminator: c::Terminator::Return(result),
        }],
    })
}
