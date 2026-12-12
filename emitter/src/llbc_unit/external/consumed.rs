//! A terminal owned projection. Only the final u32 read has scalar authority.
use super::consumed_source::Consumed;
use super::{Effects, RO, RecordContext, Result, U32, c, host, instruction, params};

fn receiver(record: c::RecordId) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access: RO })
}

pub(super) fn signature(
    plan: &Consumed,
    records: &RecordContext<'_>,
) -> Result<(c::Type, c::Type)> {
    let record = *records
        .ids
        .get(&plan.input)
        .ok_or("missing consumed receiver")?;
    Ok((
        receiver(record),
        if plan.path.is_some() {
            U32
        } else {
            c::Type::Unit
        },
    ))
}

pub(super) fn lower(
    plan: &Consumed,
    records: &RecordContext<'_>,
    effects: &mut Effects<'_>,
) -> Result<c::Function> {
    let (input, result) = signature(plan, records)?;
    let mut instructions = vec![];
    if let Some(path) = &plan.path {
        let mut record = records.ids[&plan.input];
        for (i, &field) in path.iter().enumerate() {
            let (effect, output) = if i + 1 == path.len() {
                (c::ExternalEffect::FinishU32 { record, field }, U32)
            } else {
                let c::Type::Record(child) = records
                    .layouts
                    .get(record.0)
                    .and_then(|r| r.fields.get(field))
                    .ok_or("missing consumed path")?
                    .ty
                else {
                    return Err("expected consumed product field".into());
                };
                (
                    c::ExternalEffect::CaptureRecord {
                        record,
                        field,
                        parent_access: RO,
                        access: RO,
                    },
                    receiver(child),
                )
            };
            let cap = effects.add(
                &format!("projection_{i}"),
                effect,
                &[receiver(record)],
                output,
            );
            instructions.push(host(i + 1, cap, &[i]));
            if let c::Type::External(c::ExternalType::Record { record: child, .. }) = output {
                record = child;
            }
        }
    } else {
        instructions.push(instruction(1, c::Operation::Literal(c::Value::Unit)));
    }
    Ok(c::Function {
        parameters: vec![input],
        result,
        blocks: vec![c::Block {
            parameters: params(0, &[input]),
            terminator: c::Terminator::Return(c::ValueId(instructions.len())),
            instructions,
        }],
    })
}
