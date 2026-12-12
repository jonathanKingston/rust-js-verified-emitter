//! Named targets have their own entry contract. Resolve only by original
//! declaration ID. The live helpers must be linked before admitting an
//! adapter, and may not be replaced by private record snapshots.
use super::*;
use crate::external_core::{call, instruction};
use crate::llbc_unit::external::route;
use crate::scalar_core::vectors::external_remove::fixed::registration::Handler;

fn live(
    roles: &BTreeMap<l::Id, CallSignature>,
    id: l::Id,
    parameters: &[Type],
) -> Result<c::FunctionId> {
    let signature = roles
        .get(&id)
        .ok_or_else(|| format!("unlinked live callback dependency {id}"))?;
    if signature.parameters != parameters || signature.result != Type::Unit {
        return Err("callback requires exact private live parameter identities".into());
    }
    Ok(signature.function)
}

pub(super) fn append(
    plan: &Constructor,
    roles: &BTreeMap<l::Id, CallSignature>,
    unit: &mut LoweredLlbc<'_>,
) -> Result<BTreeMap<l::Id, c::FunctionId>> {
    let mut entries = BTreeMap::new();
    let app = *unit
        .records
        .ids
        .get(&plan.state)
        .ok_or("missing state for event dispatch")?;
    let Type::Record(model) = unit.records.layouts[app.0].fields[0].ty else {
        return Err("missing child for event dispatch".into());
    };
    let record = |record, access| Type::External(c::ExternalType::Record { record, access });
    let writable = record(app, RW);
    for site in &plan.registrations {
        let std::collections::btree_map::Entry::Vacant(slot) = entries.entry(site.target) else {
            continue;
        };
        let event = *unit
            .records
            .ids
            .get(&site.event)
            .ok_or("missing nominal event")?;
        let entry = c::FunctionId(unit.functions.len());
        let body = match site.body {
            Handler::Forward { callee, flag } => {
                let parameters = vec![writable, Type::Record(event)];
                let mut required = parameters.clone();
                let mut instructions = vec![];
                let mut args = vec![0, 1];
                if let Some(value) = flag {
                    required.push(Type::Bool);
                    instructions.push(instruction(2, Op::Literal(c::Value::Bool(value))));
                    args.push(2);
                }
                let linked = live(roles, callee, &required)?;
                let result = args.len();
                instructions.push(call(result, linked, &args));
                c::Function {
                    parameters: parameters.clone(),
                    result: Type::Unit,
                    blocks: vec![c::Block {
                        parameters: parameters
                            .into_iter()
                            .enumerate()
                            .map(|(id, ty)| (ValueId(id), ty))
                            .collect(),
                        instructions,
                        terminator: c::Terminator::Return(ValueId(result)),
                    }],
                }
            }
            Handler::ClearAndObserve {
                update,
                observe,
                flag,
            } => {
                let update = live(roles, update, &[record(model, RW)])?;
                let observe = live(roles, observe, &[record(app, RO), Type::Bool])?;
                let mut effects = Effects {
                    function: entry,
                    capabilities: &mut unit.capabilities,
                    abi: unit
                        .targets
                        .external
                        .as_mut()
                        .ok_or("missing event dispatch authority")?,
                };
                route::clear_update_observe(
                    route::ClearUpdate {
                        clear_field: 1,
                        model_field: 0,
                        flag,
                    },
                    app,
                    model,
                    event,
                    update,
                    observe,
                    &mut effects,
                )
            }
        };
        unit.functions.push(body);
        slot.insert(entry);
    }
    Ok(entries)
}
