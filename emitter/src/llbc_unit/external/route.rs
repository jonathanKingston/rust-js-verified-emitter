//! Lower the ordered option clear, live capture, and checked route policy.
use super::{Effects, RO, RW, edge, host, instruction, text};
use crate::{
    llbc as l, llbc_unit::LoweredLlbc, scalar_core::owned_text::projected_mut::hash_change,
};
use core_ir as c;
use std::collections::BTreeMap;

fn route(
    source: &hash_change::Route,
    model: c::RecordId,
    enums: &BTreeMap<l::Id, c::EnumId>,
    hosts: &BTreeMap<l::Id, c::HostCapabilityId>,
    effects: &mut Effects<'_>,
) -> super::Result<c::Function> {
    let checked = |id| {
        hosts
            .get(&id)
            .copied()
            .ok_or("route requires its original checked text hosts")
    };
    let produce = checked(source.producer_host)?;
    let compare1 = checked(source.comparison_hosts[0])?;
    let compare2 = checked(source.comparison_hosts[1])?;
    let enum_id = *enums
        .get(&source.enum_type)
        .ok_or("route requires its original nominal enum")?;
    let record = model;
    let model = c::Type::External(c::ExternalType::Record { record, access: RW });
    let filter = c::Type::Enum(enum_id);
    let write = effects.add(
        "write_route_selection",
        c::ExternalEffect::WriteDataField {
            record,
            field: source.filter,
        },
        &[model, filter],
        c::Type::Unit,
    );
    let selected = |id, tag| {
        instruction(
            id,
            c::Operation::EnumConstruct {
                layout: enum_id,
                discriminant: tag,
            },
        )
    };
    let mut blocks = vec![
        c::Block {
            parameters: vec![(c::ValueId(0), model)],
            instructions: vec![
                host(1, produce, &[]),
                instruction(2, c::Operation::StringAsStr(c::ValueId(1))),
                text(3, &source.labels[0]),
                host(4, compare1, &[2, 3]),
            ],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(4),
                yes: edge(2, &[0]),
                no: edge(1, &[0, 2]),
            },
        },
        c::Block {
            parameters: vec![(c::ValueId(5), model), (c::ValueId(6), c::Type::Str)],
            instructions: vec![text(7, &source.labels[1]), host(8, compare2, &[6, 7])],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(8),
                yes: edge(3, &[5]),
                no: edge(4, &[5]),
            },
        },
    ];
    for (index, &tag) in source.values.iter().enumerate() {
        let record = 9 + index * 2;
        blocks.push(c::Block {
            parameters: vec![(c::ValueId(record), model)],
            instructions: vec![selected(record + 1, tag)],
            terminator: c::Terminator::Jump(edge(5, &[record, record + 1])),
        });
    }
    blocks.push(c::Block {
        parameters: vec![(c::ValueId(15), model), (c::ValueId(16), filter)],
        instructions: vec![host(17, write, &[15, 16])],
        terminator: c::Terminator::Return(c::ValueId(17)),
    });
    Ok(c::Function {
        parameters: vec![model],
        result: c::Type::Unit,
        blocks,
    })
}

fn clear_and_route(
    sites: &hash_change::Sites,
    app: c::RecordId,
    model: c::RecordId,
    event: c::RecordId,
    route: c::FunctionId,
    apply: c::FunctionId,
    effects: &mut Effects<'_>,
) -> c::Function {
    let parent = c::Type::External(c::ExternalType::Record {
        record: app,
        access: RW,
    });
    let shared = c::Type::External(c::ExternalType::Record {
        record: app,
        access: RO,
    });
    let child = c::Type::External(c::ExternalType::Record {
        record: model,
        access: RW,
    });
    let event = c::Type::Record(event);
    let clear = effects.add(
        "clear_route_option",
        c::ExternalEffect::WriteDataField {
            record: app,
            field: sites.clear_field,
        },
        &[
            parent,
            c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
        ],
        c::Type::Unit,
    );
    let capture = effects.add(
        "capture_route_model",
        c::ExternalEffect::CaptureRecord {
            record: app,
            field: sites.model_field,
            parent_access: RW,
            access: RW,
        },
        &[parent],
        child,
    );
    let share = effects.add(
        "share_route_parent",
        c::ExternalEffect::ShareRecord { record: app },
        &[parent],
        shared,
    );
    c::Function {
        parameters: vec![parent, event],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), parent), (c::ValueId(1), event)],
            instructions: vec![
                instruction(
                    2,
                    c::Operation::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                ),
                host(3, clear, &[0, 2]),
                host(4, capture, &[0]),
                instruction(
                    5,
                    c::Operation::Call {
                        function: route,
                        arguments: vec![c::ValueId(4)],
                    },
                ),
                host(6, share, &[0]),
                instruction(7, c::Operation::Literal(c::Value::Bool(false))),
                instruction(
                    8,
                    c::Operation::Call {
                        function: apply,
                        arguments: vec![c::ValueId(6), c::ValueId(7)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(8)),
        }],
    }
}

pub(super) fn append(
    sites: &hash_change::Sites,
    app: c::RecordId,
    model: c::RecordId,
    event: c::RecordId,
    apply: c::FunctionId,
    unit: &mut LoweredLlbc<'_>,
) -> super::Result<c::FunctionId> {
    let enum_id = unit
        .records
        .enums
        .selected_layout(sites.routing.enum_type)
        .ok_or("route requires its original nominal enum layout")?;
    let hosts = unit
        .records
        .host_signatures
        .iter()
        .map(|(&id, host)| (id, host.capability))
        .collect();
    let route_id = c::FunctionId(unit.functions.len());
    let arm = c::FunctionId(route_id.0 + 1);
    let mut effects = Effects {
        function: route_id,
        capabilities: &mut unit.capabilities,
        abi: unit
            .targets
            .external
            .as_mut()
            .ok_or("routing requires its enclosing external ABI")?,
    };
    let route = route(
        &sites.routing,
        model,
        &BTreeMap::from([(sites.routing.enum_type, enum_id)]),
        &hosts,
        &mut effects,
    )?;
    effects.function = arm;
    let dispatch = clear_and_route(sites, app, model, event, route_id, apply, &mut effects);
    unit.functions.extend([route, dispatch]);
    Ok(arm)
}

#[cfg(test)]
mod tests;
