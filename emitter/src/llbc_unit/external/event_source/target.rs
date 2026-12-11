//! Assemble the external event root from closed original callee witnesses.
use super::{GRAPH, Source};
use crate::{
    llbc as l,
    llbc_unit::{
        LoweredLlbc,
        external::{
            Effects, Result, U32, call, change_click, dispatch, edits, indexed_removal,
            instruction, model_append, model_edit, owned_args, params, set_all, submit,
        },
    },
};
use core_ir as c;
use std::collections::BTreeMap;

fn binding(
    callees: &mut BTreeMap<l::Id, c::FunctionId>,
    declaration: l::Id,
    function: c::FunctionId,
) -> Result<()> {
    if callees.insert(declaration, function).is_some() {
        return Err("external dispatch has overlapping private callee identities".into());
    }
    Ok(())
}

pub(super) fn lower(
    source: &Source<'_>,
    root: c::FunctionId,
    unit: &mut LoweredLlbc<'_>,
) -> Result<c::Function> {
    let prefix = &source.dispatch.prefix;
    let layout = |id| unit.records.ids.get(&id).copied().ok_or(GRAPH);
    let app = layout(prefix.record)?;
    let event = layout(prefix.event_nominal)?;
    let model = layout(source.view.roles().model)?;
    let row = layout(source.view.roles().task)?;
    let apply = source.append_render(unit)?;
    let route = source.append_route(apply, unit)?;

    let mut callees = BTreeMap::new();
    binding(&mut callees, source.apply_declaration, apply)?;
    let required_id = source.header.required.declaration;
    let required = unit.calls.get(&required_id).ok_or(GRAPH)?;
    binding(&mut callees, required_id, required.function)?;
    let event_value = c::Type::Record(event);
    let helpers = &source.arms.helpers;
    for (declaration, parameters) in [
        (helpers.closest, &[event_value, c::Type::Str][..]),
        (helpers.matches, &[event_value, c::Type::Str][..]),
        (helpers.target_id, &[event_value][..]),
    ] {
        let original = unit.calls.get(&declaration).ok_or(GRAPH)?;
        let adapter = owned_args::lower(original, parameters)?;
        let function = c::FunctionId(unit.functions.len());
        unit.functions.push(adapter);
        binding(&mut callees, declaration, function)?;
    }
    let ordinary = unit
        .records
        .host_signatures
        .iter()
        .map(|(&declaration, host)| (declaration, host.capability))
        .collect();
    let records = &unit.records.ids;
    let abi = unit.targets.external.as_mut().ok_or(GRAPH)?;
    abi.roots.push(root);
    let capabilities = &mut unit.capabilities;
    let functions = &mut unit.functions;
    let mut reserve = |lower: &mut dyn FnMut(&mut Effects<'_>) -> Result<c::Function>| {
        let function = c::FunctionId(functions.len());
        let body = lower(&mut Effects {
            function,
            capabilities,
            abi,
        })?;
        functions.push(body);
        Ok::<_, String>(function)
    };

    let arms = &source.arms;
    let changes = &arms.mutations;
    let field = source.apply.render_editing.field;
    let observed = c::Type::External(c::ExternalType::U32Observation { record: app, field });
    let by_id = reserve(&mut |effects| {
        indexed_removal::lower_change(&changes.id_change, records, U32, effects)
    })?;
    let toggle = reserve(&mut |_| {
        Ok(indexed_removal::lower_wrapper(
            &changes.toggle,
            model,
            by_id,
            U32,
        ))
    })?;
    binding(&mut callees, changes.toggle.function, toggle)?;
    let remove = reserve(&mut |_| {
        Ok(indexed_removal::lower_wrapper(
            &changes.remove,
            model,
            by_id,
            U32,
        ))
    })?;
    binding(&mut callees, changes.remove.function, remove)?;
    let by_observed_id = reserve(&mut |effects| {
        indexed_removal::lower_change(&changes.id_change, records, observed, effects)
    })?;
    let remove_observed = reserve(&mut |_| {
        Ok(indexed_removal::lower_wrapper(
            &changes.remove,
            model,
            by_observed_id,
            observed,
        ))
    })?;
    let edit = reserve(&mut |effects| {
        model_edit::lower(
            &changes.model_title,
            records,
            (app, field),
            (changes.remove.function, remove_observed),
            effects,
        )
    })?;
    binding(&mut callees, changes.model_title.editor, edit)?;
    let set = reserve(&mut |effects| set_all::lower(&changes.set_all, records, effects))?;
    binding(&mut callees, changes.set_all_declaration, set)?;
    let clear =
        reserve(&mut |effects| indexed_removal::lower_clear(&changes.clear, records, effects))?;
    binding(&mut callees, changes.clear_declaration, clear)?;
    let add_source = &arms.submit.checked.source;
    let add =
        reserve(&mut |effects| Ok(model_append::lower(&add_source.append, model, row, effects)))?;
    binding(&mut callees, add_source.append_callee, add)?;

    let submit = reserve(&mut |effects| {
        submit::lower(&arms.submit.checked, records, &ordinary, &callees, effects)
    })?;
    let change = reserve(&mut |effects| {
        change_click::lower(&arms.change.checked, records, &ordinary, &callees, effects)
    })?;
    let click = reserve(&mut |effects| {
        change_click::lower(&arms.click.checked, records, &ordinary, &callees, effects)
    })?;
    let edit_bindings = edits::Bindings {
        layouts: records,
        ordinary: &ordinary,
        callees: &callees,
    };
    let begin =
        reserve(&mut |effects| edits::lower_begin(&arms.begin.checked, &edit_bindings, effects))?;
    let finish =
        reserve(&mut |effects| edits::lower_finish(&arms.finish.checked, &edit_bindings, effects))?;
    binding(&mut callees, arms.finish.declaration, finish)?;
    let keyboard = reserve(&mut |effects| {
        edits::lower_keyboard(
            &arms.keyboard.checked,
            &edits::Bindings {
                layouts: records,
                ordinary: &ordinary,
                callees: &callees,
            },
            effects,
        )
    })?;
    let app_type = c::Type::External(c::ExternalType::Record {
        record: app,
        access: c::RecordAccess::ReadWrite,
    });
    let literal = arms.finish.literal.ok_or(GRAPH)?;
    let finish_literal =
        reserve(&mut |_| Ok(pass_boolean([app_type, event_value], finish, literal)))?;
    let selected = BTreeMap::from([
        (arms.submit.tag, submit),
        (arms.change.tag, change),
        (arms.click.tag, click),
        (arms.begin.tag, begin),
        (arms.finish.tag, finish_literal),
        (arms.keyboard.tag, keyboard),
        (source.route_tag, route),
    ]);
    dispatch::lower(prefix, app, event, &selected)
}

pub(super) fn pass_boolean(
    inputs: [c::Type; 2],
    callee: c::FunctionId,
    value: bool,
) -> c::Function {
    c::Function {
        parameters: inputs.to_vec(),
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: params(0, &inputs),
            instructions: vec![
                instruction(2, c::Operation::Literal(c::Value::Bool(value))),
                call(3, callee, &[0, 1, 2]),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    }
}
