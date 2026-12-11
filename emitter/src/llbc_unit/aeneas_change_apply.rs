//! Inspect the original checked browser target for its private live Apply.
//! This link observes the existing lowering without replacing any Core body.

use super::{PrivateDependencies, lower_configured};
use crate::{
    aeneas_change_set_all::CheckedChangeSetAll,
    aeneas_core::qualified_rust_path,
    compilation::{HostTargets, aeneas_live::Registry},
    llbc as l,
    llbc_host_capabilities::ResolvedCapability,
};
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};

const TARGET: &str = "checked Change does not reach the original private live Apply schedule";
const WORD: c::Type = c::Type::UInt(c::UInt::U32);
const RO: c::RecordAccess = c::RecordAccess::ReadOnly;
const RW: c::RecordAccess = c::RecordAccess::ReadWrite;

#[derive(Clone, Copy)]
pub(crate) struct ApplyLayout {
    pub(crate) app: c::RecordId,
    pub(crate) model: c::RecordId,
    pub(crate) model_field: usize,
    pub(crate) editing_field: usize,
}

fn record(record: c::RecordId, access: c::RecordAccess) -> c::Type {
    c::Type::External(c::ExternalType::Record { record, access })
}

fn selected_arm(dispatch: &c::Function, tag: u32) -> Option<c::FunctionId> {
    let mut arms = dispatch.blocks.iter().filter_map(|block| {
        let [.., literal, compare] = block.instructions.as_slice() else { return None; };
        if !matches!(literal.operation, c::Operation::Literal(c::Value::UInt { ty: c::UInt::U32, value }) if value == u64::from(tag))
            || !matches!(compare.operation, c::Operation::Compare { ty: WORD, op: c::Comparison::Equal, right, .. } if right == literal.result)
        { return None; }
        let c::Terminator::Branch { condition, yes, .. } = &block.terminator else { return None; };
        if *condition != compare.result { return None; }
        let [call] = dispatch.blocks.get(yes.target.0)?.instructions.as_slice() else { return None; };
        let c::Operation::Call { function, arguments } = &call.operation else { return None; };
        let callee_block = &dispatch.blocks[yes.target.0];
        if !arguments.iter().copied().eq(callee_block.parameters.iter().map(|(value, _)| *value))
            || !matches!(callee_block.terminator, c::Terminator::Return(value) if value == call.result)
        { return None; }
        Some(*function)
    });
    let found = arms.next()?;
    arms.next().is_none().then_some(found)
}

fn apply_callee(
    change: &c::Function,
    app: c::RecordId,
    abi: &c::ExternalAbi,
) -> Option<c::FunctionId> {
    let mut calls = change.blocks.iter().filter_map(|block| {
        let [(input, app_type), (changed, flag_type)] = block.parameters.as_slice() else {
            return None;
        };
        if *app_type != record(app, RW) || *flag_type != c::Type::Bool {
            return None;
        }
        let [borrow, invoke] = block.instructions.as_slice() else {
            return None;
        };
        let c::Operation::HostCall {
            capability,
            arguments,
        } = &borrow.operation
        else {
            return None;
        };
        if arguments != &[*input]
            || abi.effect(*capability) != Some(c::ExternalEffect::ShareRecord { record: app })
        {
            return None;
        }
        let c::Operation::Call {
            function,
            arguments,
        } = &invoke.operation
        else {
            return None;
        };
        if arguments != &[borrow.result, *changed]
            || !matches!(block.terminator, c::Terminator::Return(value) if value == invoke.result)
        {
            return None;
        }
        Some(*function)
    });
    let found = calls.next()?;
    calls.next().is_none().then_some(found)
}

fn host_effect(
    step: &c::Instruction,
    input: c::ValueId,
    expected: c::ExternalEffect,
    abi: &c::ExternalAbi,
) -> bool {
    matches!(&step.operation, c::Operation::HostCall { capability, arguments }
        if arguments == &[input] && abi.effect(*capability) == Some(expected))
}

fn edge(edge: &c::Edge, to: usize, app: c::ValueId) -> bool {
    edge.target == c::BlockId(to) && edge.arguments == [app]
}

pub(crate) fn check_apply(
    layout: ApplyLayout,
    functions: &[c::Function],
    id: c::FunctionId,
    abi: &c::ExternalAbi,
) -> Result<(), String> {
    let app_type = record(layout.app, RO);
    let model_type = record(layout.model, RO);
    let absent = || TARGET.to_owned();
    let apply = functions.get(id.0).ok_or_else(absent)?;
    if apply.parameters != [app_type, c::Type::Bool]
        || apply.result != c::Type::Unit
        || abi.roots.contains(&id)
    {
        return Err(absent());
    }
    let [choose, save, render] = apply.blocks.as_slice() else {
        return Err(absent());
    };
    let [(app, app_param), (flag, flag_param)] = choose.parameters.as_slice() else {
        return Err(absent());
    };
    let [(save_app, save_param)] = save.parameters.as_slice() else {
        return Err(absent());
    };
    let [(render_app, render_param)] = render.parameters.as_slice() else {
        return Err(absent());
    };
    let [early_model, write] = save.instructions.as_slice() else {
        return Err(absent());
    };
    let [late_model, late_editing, view] = render.instructions.as_slice() else {
        return Err(absent());
    };
    let capture = c::ExternalEffect::CaptureRecord {
        record: layout.app,
        field: layout.model_field,
        parent_access: RO,
        access: RO,
    };
    let editing = c::ExternalEffect::ReadOptionalU32Field {
        record: layout.app,
        field: layout.editing_field,
        access: RO,
    };
    let editing_type = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: layout.app,
        field: layout.editing_field,
    });
    let call = |instruction: &c::Instruction, args: &[c::ValueId], types: &[c::Type]| {
        matches!(&instruction.operation, c::Operation::Call { function, arguments }
            if arguments == args && *function != id && !abi.roots.contains(function)
            && functions.get(function.0).is_some_and(|body| body.parameters == types && body.result == c::Type::Unit))
    };
    if [*app_param, *save_param, *render_param] != [app_type; 3]
        || *flag_param != c::Type::Bool
        || !choose.instructions.is_empty()
        || !matches!(&choose.terminator, c::Terminator::Branch { condition, yes, no }
            if condition == flag && edge(yes, 1, *app) && edge(no, 2, *app))
        || !host_effect(early_model, *save_app, capture, abi)
        || !call(write, &[early_model.result], &[model_type])
        || !matches!(&save.terminator, c::Terminator::Jump(next) if edge(next, 2, *save_app))
        || !host_effect(late_model, *render_app, capture, abi)
        || !host_effect(late_editing, *render_app, editing, abi)
        || !call(
            view,
            &[late_model.result, late_editing.result],
            &[model_type, editing_type],
        )
        || !matches!(render.terminator, c::Terminator::Return(value) if value == view.result)
    {
        return Err(absent());
    }
    Ok(())
}

pub(crate) fn bind_original(
    source: &l::Source,
    authorized: &[ResolvedCapability],
    change: &CheckedChangeSetAll<'_>,
    namespace: &str,
    apply_name: &str,
    site: &super::ChangeSetAllSite,
) -> Result<(c::CompilationUnit, HostTargets, c::FunctionId), String> {
    let profile = source.translated.pointer_width()?;
    let roots = ["mount", "on_event", "unmount"].map(str::to_owned);
    let selected = BTreeSet::from([0, 1, 2]);
    let lowered = lower_configured(
        source,
        &roots,
        profile,
        authorized,
        true,
        Some(&selected),
        PrivateDependencies::default(),
    )?;
    let abi = lowered.targets.external.as_ref().ok_or(TARGET)?;
    let app = *lowered.records.ids.get(&site.app).ok_or(TARGET)?;
    let model = *lowered.records.ids.get(&site.model).ok_or(TARGET)?;
    let dispatch = c::FunctionId(1);
    if !abi.roots.contains(&dispatch) {
        return Err(TARGET.into());
    }
    let change_id = selected_arm(&lowered.functions[dispatch.0], change.arm().tag).ok_or(TARGET)?;
    let apply =
        apply_callee(lowered.functions.get(change_id.0).ok_or(TARGET)?, app, abi).ok_or(TARGET)?;
    check_apply(
        ApplyLayout {
            app,
            model,
            model_field: site.model_field,
            editing_field: site.editing_field,
        },
        &lowered.functions,
        apply,
        abi,
    )?;

    let qualify = |path| qualified_rust_path(namespace, &source.translated.crate_name, path);
    let mut record_ids = BTreeMap::new();
    let mut enum_ids = BTreeMap::new();
    for decl in source.translated.type_decls.iter().flatten() {
        let Some(name) = qualify(&decl.item_meta.name) else {
            continue;
        };
        if let Some(&id) = lowered.records.ids.get(&decl.def_id)
            && record_ids.insert(name.clone(), id).is_some()
        {
            return Err(TARGET.into());
        }
        if let Some(id) = lowered.records.enums.selected_layout(decl.def_id)
            && enum_ids.insert(name, id).is_some()
        {
            return Err(TARGET.into());
        }
    }
    let (program, capabilities, targets) = lowered.into_artifacts();
    let registry = Registry {
        program,
        profile,
        declarations: BTreeMap::from([(apply_name.to_owned(), apply)]),
        record_ids: &record_ids,
        enum_ids: &enum_ids,
        capabilities,
        targets,
    };
    change.check_registry(&registry)?;
    let exports = roots
        .into_iter()
        .enumerate()
        .map(|(id, name)| c::Export {
            name,
            function: c::FunctionId(id),
        })
        .collect();
    let external = registry.targets.external.clone().ok_or(TARGET)?;
    let unit = c::CompilationUnit::validate_with_external_hosts(
        registry.program.functions,
        exports,
        profile,
        registry.program.records,
        registry.program.enums,
        registry.capabilities,
        external,
    )
    .map_err(|error| error.to_string())?;
    Ok((unit, registry.targets, apply))
}

#[cfg(test)]
pub(crate) fn refuse_confused_apply(
    unit: &c::CompilationUnit,
    id: c::FunctionId,
    abi: &c::ExternalAbi,
) {
    let mut functions: Vec<_> = unit
        .functions()
        .iter()
        .map(|function| function.ir().clone())
        .collect();
    let c::Type::External(c::ExternalType::Record {
        record: app,
        access: RO,
    }) = functions[id.0].parameters[0]
    else {
        panic!("expected the original read-only App");
    };
    let c::Type::Record(model) = unit.records()[app.0].fields[0].ty else {
        panic!("expected the original Model");
    };
    let layout = ApplyLayout {
        app,
        model,
        model_field: 0,
        editing_field: 1,
    };
    check_apply(layout, &functions, id, abi).unwrap();

    let original = functions[id.0].clone();
    for impostor in [c::Type::Record(app), record(app, RW)] {
        functions[id.0].parameters[0] = impostor;
        assert!(check_apply(layout, &functions, id, abi).is_err());
    }
    functions[id.0] = original.clone();
    functions[id.0].blocks[2].instructions.swap(0, 1);
    assert!(check_apply(layout, &functions, id, abi).is_err());
    functions[id.0] = original;

    let c::Operation::HostCall { capability, .. } =
        functions[id.0].blocks[2].instructions[1].operation
    else {
        panic!("expected the original editing getter");
    };
    for effect in [
        c::ExternalEffect::ReadOptionalU32Field {
            record: app,
            field: 1,
            access: RW,
        },
        c::ExternalEffect::ReadOptionalU32Field {
            record: app,
            field: 0,
            access: RO,
        },
        c::ExternalEffect::CaptureRecord {
            record: app,
            field: 0,
            parent_access: RO,
            access: RO,
        },
    ] {
        let mut forged = abi.clone();
        forged
            .capabilities
            .iter_mut()
            .find(|entry| entry.id == capability)
            .unwrap()
            .effect = effect;
        assert!(check_apply(layout, &functions, id, &forged).is_err());
    }
}
