//! Lower the ordered option clear, live capture, and checked route policy.
use super::{Effects, RO, RW, edge, host, instruction, text};
use crate::{llbc_unit::LoweredLlbc, scalar_core::owned_text::projected_mut::hash_change};
use core_ir as c;

#[derive(Clone, Copy)]
pub(super) enum RouteCall {
    Host(c::HostCapabilityId),
    Function(c::FunctionId),
}

impl RouteCall {
    fn invoke(self, value: usize, arguments: &[usize]) -> c::Instruction {
        match self {
            Self::Host(capability) => host(value, capability, arguments),
            Self::Function(function) => super::call(value, function, arguments),
        }
    }
}

pub(super) fn route(
    source: &hash_change::Route,
    model: c::RecordId,
    enum_id: c::EnumId,
    [produce, compare1, compare2]: [RouteCall; 3],
    effects: &mut Effects<'_>,
) -> c::Function {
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
                produce.invoke(1, &[]),
                instruction(2, c::Operation::StringAsStr(c::ValueId(1))),
                text(3, &source.labels[0]),
                compare1.invoke(4, &[2, 3]),
            ],
            terminator: c::Terminator::Branch {
                condition: c::ValueId(4),
                yes: edge(2, &[0]),
                no: edge(1, &[0, 2]),
            },
        },
        c::Block {
            parameters: vec![(c::ValueId(5), model), (c::ValueId(6), c::Type::Str)],
            instructions: vec![text(7, &source.labels[1]), compare2.invoke(8, &[6, 7])],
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
    c::Function {
        parameters: vec![model],
        result: c::Type::Unit,
        blocks,
    }
}

pub(super) fn clear_and_route(
    sites: &hash_change::Sites,
    app: c::RecordId,
    model: c::RecordId,
    event: c::RecordId,
    route: c::FunctionId,
    apply: c::FunctionId,
    effects: &mut Effects<'_>,
) -> c::Function {
    clear_update_observe(
        ClearUpdate {
            clear_field: sites.clear_field,
            model_field: sites.model_field,
            flag: false,
        },
        app,
        model,
        event,
        route,
        apply,
        effects,
    )
}

pub(in crate::llbc_unit) struct ClearUpdate {
    pub clear_field: usize,
    pub model_field: usize,
    pub flag: bool,
}

pub(in crate::llbc_unit) fn clear_update_observe(
    sites: ClearUpdate,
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
                instruction(7, c::Operation::Literal(c::Value::Bool(sites.flag))),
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
    let checked = |id| {
        unit.records
            .host_signatures
            .get(&id)
            .map(|host| RouteCall::Host(host.capability))
            .ok_or("route requires its original checked text hosts")
    };
    let routing = &sites.routing;
    let calls = [
        checked(routing.producer_host)?,
        checked(routing.comparison_hosts[0])?,
        checked(routing.comparison_hosts[1])?,
    ];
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
    let route = route(routing, model, enum_id, calls, &mut effects);
    effects.function = arm;
    let dispatch = clear_and_route(sites, app, model, event, route_id, apply, &mut effects);
    unit.functions.extend([route, dispatch]);
    Ok(arm)
}

#[cfg(test)]
mod tests;
