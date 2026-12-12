//! The constructor owns its model. A later handler mutates the captured
//! host record. Both use the same private selection function, so no host
//! operation is moved across the store or repeated for the other mode.
use super::*;
use crate::external_core::{call, edge, host, instruction};
use crate::scalar_core::owned_text::projected_mut::hash_change::checked::Update;
use c::{Block, Terminator as End};

fn selection(
    update: &Update,
    layout: c::EnumId,
    records: &RecordContext<'_>,
) -> Result<c::Function> {
    let [produce, first, second] = update.hosts().map(|id| {
        records
            .host_signatures
            .get(&id)
            .ok_or("missing checked text host")
    });
    let produce = produce?;
    let (first, second) = (first?, second?);
    let Type::Result(result) = produce.result else {
        return Err("missing checked text Result".into());
    };
    if !produce.parameters.is_empty()
        || result.payload(c::ResultArm::Ok) != Type::String
        || [first, second]
            .iter()
            .any(|cmp| cmp.parameters != [Type::Str, Type::Str] || cmp.result != Type::Bool)
    {
        return Err("invalid checked selection host signature".into());
    }
    let label = |id, i: usize| {
        instruction(
            id,
            Op::Literal(c::Value::Str(update.route.labels[i].as_str().into())),
        )
    };
    let mut blocks = vec![
        Block {
            parameters: vec![],
            instructions: vec![host(0, produce.capability, &[])],
            terminator: End::MatchResult {
                result: ValueId(0),
                ok: edge(1, &[]),
                err: edge(6, &[]),
            },
        },
        Block {
            parameters: vec![(ValueId(1), Type::String)],
            instructions: vec![
                instruction(2, Op::StringAsStr(ValueId(1))),
                label(3, 0),
                host(4, first.capability, &[2, 3]),
            ],
            terminator: End::Branch {
                condition: ValueId(4),
                yes: edge(3, &[]),
                no: edge(2, &[2]),
            },
        },
        Block {
            parameters: vec![(ValueId(5), Type::Str)],
            instructions: vec![label(6, 1), host(7, second.capability, &[5, 6])],
            terminator: End::Branch {
                condition: ValueId(7),
                yes: edge(4, &[]),
                no: edge(5, &[]),
            },
        },
    ];
    let outcome = |id, parameters, discriminant| Block {
        parameters,
        instructions: vec![instruction(
            id,
            Op::EnumConstruct {
                layout,
                discriminant,
            },
        )],
        terminator: End::Return(ValueId(id)),
    };
    for (i, tag) in update.route.values.into_iter().enumerate() {
        blocks.push(outcome(8 + i, vec![], tag));
    }
    blocks.push(outcome(
        12,
        vec![(ValueId(11), result.payload(c::ResultArm::Err))],
        update.error,
    ));
    Ok(c::Function {
        parameters: vec![],
        result: Type::Enum(layout),
        blocks,
    })
}

pub(super) fn append(
    update: &Update,
    model: c::RecordId,
    live: bool,
    unit: &mut LoweredLlbc<'_>,
) -> Result<(CallSignature, Option<CallSignature>)> {
    let layout = unit
        .records
        .enums
        .selected_layout(update.route.enum_type)
        .ok_or("missing nominal selection layout")?;
    let field = update.route.filter;
    if unit.records.layouts[model.0]
        .fields
        .get(field)
        .map(|f| f.ty)
        != Some(Type::Enum(layout))
    {
        return Err("selection field disagrees with the checked setter".into());
    }
    let select = c::FunctionId(unit.functions.len());
    unit.functions
        .push(selection(update, layout, &unit.records)?);
    let write = |function, receiver, store| {
        let parameters = vec![receiver];
        let role = CallSignature {
            function,
            parameters: parameters.clone(),
            result: Type::Unit,
        };
        let body = c::Function {
            parameters,
            result: Type::Unit,
            blocks: vec![Block {
                parameters: vec![(ValueId(0), receiver)],
                instructions: vec![call(1, select, &[]), store],
                terminator: End::Return(ValueId(2)),
            }],
        };
        (role, body)
    };
    let (owned, body) = write(
        c::FunctionId(unit.functions.len()),
        Type::RecordRef {
            record: model,
            access: RW,
        },
        instruction(
            2,
            Op::RecordWrite {
                record: ValueId(0),
                field,
                value: ValueId(1),
            },
        ),
    );
    unit.functions.push(body);
    if !live {
        return Ok((owned, None));
    }
    let function = c::FunctionId(unit.functions.len());
    let receiver = Type::External(c::ExternalType::Record {
        record: model,
        access: RW,
    });
    let mut effects = Effects {
        function,
        capabilities: &mut unit.capabilities,
        abi: unit
            .targets
            .external
            .as_mut()
            .ok_or("missing live selection authority")?,
    };
    let capability = effects.add(
        "write_checked_selection",
        c::ExternalEffect::WriteDataField {
            record: model,
            field,
        },
        &[receiver, Type::Enum(layout)],
        Type::Unit,
    );
    let (live, body) = write(function, receiver, host(2, capability, &[0, 1]));
    unit.functions.push(body);
    Ok((owned, Some(live)))
}

#[cfg(test)]
mod tests;
