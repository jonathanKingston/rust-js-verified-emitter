//! Lower a checked constructor. The writable state stays Core-owned until
//! the public return. Event handlers receive the live host identity later.
use super::*;
use crate::external_core::{Effects, RO, RW};
use crate::scalar_core::vectors::external_remove::fixed::registration::Constructor;
pub(super) fn check<'s>(
    source: &'s l::Source,
    root: &'s l::Declaration,
    records: &RecordContext<'s>,
    bindings: &[u8],
) -> Result<Constructor> {
    let callbacks = crate::llbc_callback_targets::resolve(source, bindings)?;
    crate::scalar_core::vectors::external_remove::fixed::registration::check(
        source, root, records, &callbacks,
    )
}
use c::{Operation as Op, Type, ValueId};

pub(super) fn callees(plan: &Constructor) -> impl Iterator<Item = l::Id> + '_ {
    let init = &plan.initial;
    [
        init.create,
        init.install,
        init.lookup,
        init.method,
        init.consume,
        plan.lookup,
    ]
    .into_iter()
    .chain(
        plan.registrations
            .iter()
            .flat_map(|r| r.attach.receiver.into_iter().chain([r.attach.consume])),
    )
}

#[derive(Default)]
struct Body(Vec<c::Instruction>);
impl Body {
    fn push(&mut self, operation: Op) -> ValueId {
        let result = ValueId(self.0.len());
        self.0.push(c::Instruction { result, operation });
        result
    }
    fn call(&mut self, function: c::FunctionId, args: &[ValueId]) -> ValueId {
        self.push(Op::Call {
            function,
            arguments: args.to_vec(),
        })
    }
    fn lookup(&mut self, function: c::FunctionId, text: &str) -> ValueId {
        let selector = self.push(Op::Literal(c::Value::Str(text.into())));
        self.call(function, &[selector])
    }
}

mod handlers;
mod route;

pub(super) fn lower(
    plan: &Constructor,
    callbacks: &external::Registered<'_>,
    constructor: c::FunctionId,
    hosts: &BTreeMap<l::Id, &ResolvedCapability>,
    unit: &mut LoweredLlbc<'_>,
) -> Result<c::Function> {
    use crate::scalar_core::vectors::external_remove::fixed::registration::Handler;
    let state = *unit
        .records
        .ids
        .get(&plan.state)
        .ok_or("missing callback state")?;
    let Type::Record(model) = unit.records.layouts[state.0].fields[0].ty else {
        return Err("missing constructor model".into());
    };
    let init = &plan.initial;
    let uses_live = plan.registrations.iter().any(
        |site| matches!(site.body,Handler::ClearAndObserve {update,..} if update==init.update),
    );
    let (owned, live) = route::append(&plan.update, model, uses_live, unit)?;
    let mut live_roles = BTreeMap::new();
    if let Some(role) = live {
        live_roles.insert(init.update, role);
    }
    callbacks.append(model, &mut live_roles, unit)?;
    let registered = handlers::append(plan, &live_roles, unit)?;
    let layout = |id| {
        unit.records
            .ids
            .get(&id)
            .copied()
            .ok_or_else(|| format!("missing registration layout {id}"))
    };
    let private = |id| {
        unit.calls
            .get(&id)
            .map(|s| s.function)
            .ok_or_else(|| format!("unlinked constructor dependency {id}"))
    };
    let element = layout(
        plan.registrations
            .first()
            .ok_or("missing registration")?
            .attach
            .element,
    )?;
    let mut b = Body::default();
    let data = b.call(private(init.create)?, &[]);
    let empty = b.push(Op::OptionNone(c::OptionPayload::UInt(c::UInt::U32)));
    let vector = b.push(Op::VectorEmpty(c::VectorElement::Record(element)));
    let value = b.push(Op::Record {
        record: state,
        fields: vec![data, empty, vector],
    });
    let owner = b.push(Op::RecordAllocate { value, access: RW });
    let field = b.push(Op::RecordProject {
        record: owner,
        field: 0,
    });
    b.call(owned.function, &[field]);
    b.call(private(init.install)?, &[]);
    // This state is private until the constructor returns. Reuse the checked
    // consumer on a fresh read-only snapshot, never on a copy of a callback's
    // already published state. Later callbacks reborrow the live object.
    let observer = live_roles
        .get(&init.observe)
        .ok_or("missing initial observer")?;
    let view = Type::External(c::ExternalType::Record {
        record: state,
        access: RO,
    });
    if observer.parameters != [view, Type::Bool] || observer.result != Type::Unit {
        return Err("wrong initial observation signature".into());
    }
    let observe = Effects {
        function: constructor,
        capabilities: &mut unit.capabilities,
        abi: unit
            .targets
            .external
            .as_mut()
            .ok_or("missing observation authority")?,
    }
    .add(
        "observe_owned",
        c::ExternalEffect::ObserveOwnedState { constructor, state },
        &[Type::Record(state)],
        view,
    );
    let value = b.push(Op::RecordSnapshot(owner));
    let read = b.push(Op::HostCall {
        capability: observe,
        arguments: vec![value],
    });
    let flag = b.push(Op::Literal(c::Value::Bool(init.flag)));
    b.call(observer.function, &[read, flag]);
    let first = b.lookup(private(init.lookup)?, &init.selector);
    let argument = b.push(Op::RecordAllocate {
        value: first,
        access: RO,
    });
    let action = b.call(private(init.method)?, &[argument]);
    b.call(private(init.consume)?, &[action]);
    let root = b.lookup(private(plan.lookup)?, &plan.selector);
    let mut effects = Effects {
        function: constructor,
        capabilities: &mut unit.capabilities,
        abi: unit
            .targets
            .external
            .as_mut()
            .ok_or("callback registration lacks an external ABI")?,
    };
    let mut handlers = BTreeMap::new();
    for (i, site) in plan.registrations.iter().enumerate() {
        let step = &site.attach;
        let handle = layout(step.element)?;
        let event = layout(site.event)?;
        let operation = hosts
            .get(&site.host)
            .ok_or("unauthorized function registration")?;
        let target = *registered
            .get(&site.target)
            .ok_or("missing private callback target")?;
        let capability = *handlers.entry((site.host, site.target)).or_insert_with(|| {
            let capability = effects.add(
                &format!("register_{i}"),
                c::ExternalEffect::RegisterEvent {
                    constructor,
                    target,
                    state,
                    event,
                    guard_event: true,
                    handle,
                },
                &[],
                Type::Record(handle),
            );
            unit.targets.imports.push(HostMapping {
                capability,
                specifier: operation.target_module.clone(),
                exported_name: operation.target_export.clone(),
            });
            capability
        });
        let listener = b.push(Op::HostCall {
            capability,
            arguments: vec![],
        });
        let receiver = match step.receiver {
            Some(make) => b.call(private(make)?, &[]),
            None => root,
        };
        let text = b.push(Op::Literal(c::Value::Str(step.text.as_str().into())));
        let left = b.push(Op::RecordField {
            record: receiver,
            field: step.receiver_field,
        });
        let right = b.push(Op::RecordField {
            record: listener,
            field: step.element_field,
        });
        let attach = unit
            .records
            .host_signatures
            .get(&step.host)
            .ok_or("unauthorized attachment")?;
        let result = b.push(Op::HostCall {
            capability: attach.capability,
            arguments: vec![left, text, right],
        });
        b.call(private(step.consume)?, &[result]);
        let vector = b.push(Op::RecordRead {
            record: owner,
            field: step.field,
        });
        let updated = b.push(Op::VectorAppendWithCapacityTrap {
            vector,
            value: listener,
        });
        b.push(Op::RecordWrite {
            record: owner,
            field: step.field,
            value: updated,
        });
    }
    let result = b.push(Op::RecordSnapshot(owner));
    Ok(c::Function {
        parameters: vec![],
        result: Type::Record(state),
        blocks: vec![c::Block {
            parameters: vec![],
            instructions: b.0,
            terminator: c::Terminator::Return(result),
        }],
    })
}
