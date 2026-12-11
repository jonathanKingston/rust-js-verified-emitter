use super::{Artifacts, MountRoles};
use crate::{aeneas_drain, aeneas_restore_prefix::check_storage};
use core_ir as c;
use serde::Deserialize;
use std::collections::BTreeSet;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(super) struct FirstRender {
    format: String,
    artifacts: Artifacts,
    mount: String,
    pub(super) render: String,
    pub(super) first_view: String,
    pub(super) route_hosts: Vec<String>,
    pub(super) install_hosts: Vec<String>,
    save: bool,
}

impl FirstRender {
    pub(super) fn from_replay(
        bytes: &[u8],
        trusted: &[u8],
        files: aeneas_drain::SourceFiles<'_>,
        mount: &str,
    ) -> Result<Self, String> {
        if bytes != trusted {
            return Err("first render requires its exact source witness bytes".into());
        }
        let witness: Self = serde_json::from_slice(bytes).map_err(|err| err.to_string())?;
        if witness.format != "aeneas-owned-first-render-v1"
            || !witness.artifacts.matches(files)
            || witness.mount != mount
            || witness.render != "TodoMvcModel.view.render"
            || witness.first_view != "TodoMvcModel.todo.view"
            || witness.save
            || witness.route_hosts != ["dom_hash", "dom_text_eq"]
            || witness.install_hosts != ["dom_query", "dom_html"]
        {
            return Err("first render differs from the owned source premise".into());
        }
        Ok(witness)
    }
}

impl FirstRender {
    pub(super) fn check(
        &self,
        unit: &c::CompilationUnit,
        mount: c::FunctionId,
        storage: c::FunctionId,
        roles: &MountRoles,
        expected_renderer: Option<(c::FunctionId, c::FunctionId)>,
    ) -> Result<(), &'static str> {
        use c::Operation as Op;
        let funcs = unit
            .functions()
            .iter()
            .map(|function| function.ir().clone())
            .collect::<Vec<_>>();
        let caps = unit.host_capabilities();
        let root = funcs.get(mount.0).ok_or("unknown mount function")?;
        let [entry] = root.blocks.as_slice() else {
            return Err("mount first render must follow its original single entry block");
        };
        let [
            load,
            route,
            install,
            editing,
            listeners,
            app,
            save,
            apply,
            ..,
        ] = entry.instructions.as_slice()
        else {
            return Err("mount before first render has a different source schedule");
        };
        if !root.parameters.is_empty()
            || !matches!(load.operation, Op::Call { function, ref arguments }
                if function == storage && arguments.is_empty())
            || !matches!(route.operation, Op::Call { function, ref arguments }
                if function == roles.route && arguments.as_slice() == [load.result])
            || !matches!(install.operation, Op::Call { function, ref arguments }
                if function == roles.install && arguments.is_empty())
            || !matches!(
                editing.operation,
                Op::OptionNone(c::OptionPayload::UInt(c::UInt::U32))
            )
            || !matches!(listeners.operation, Op::VectorEmpty(c::VectorElement::Record(id)) if id == roles.listener)
            || !matches!(app.operation, Op::Record { record, ref fields }
                if record == roles.app && fields.as_slice() == [route.result, editing.result, listeners.result])
            || !matches!(save.operation, Op::Literal(c::Value::Bool(false)))
            || !matches!(apply.operation, Op::Call { function, ref arguments }
                if function == roles.apply && arguments.as_slice() == [app.result, save.result])
        {
            return Err("mount first render does not use the freshly routed App");
        }
        if unit.profile() != c::PointerWidth::Bits64
            || unit.signature(storage) != Some((&[], c::Type::Record(roles.model)))
        {
            return Err("mount storage must produce an owned Model on the pinned target");
        }
        check_storage(
            funcs
                .get(storage.0..mount.0)
                .ok_or("unknown storage prefix")?,
            caps,
            unit.records(),
            storage,
            roles.model,
        )?;
        check_scalar_scope(&funcs, caps, roles.route, &self.route_hosts)?;
        check_scalar_scope(&funcs, caps, roles.install, &self.install_hosts)?;
        check_no_save(&funcs, roles.apply, roles.model, expected_renderer)
    }
}

fn scalar(ty: c::Type) -> bool {
    matches!(
        ty,
        c::Type::UInt(_) | c::Type::Str | c::Type::String | c::Type::Bool | c::Type::Unit
    )
}

pub(super) fn check_scalar_scope(
    funcs: &[c::Function],
    caps: &[c::HostCapability],
    root: c::FunctionId,
    expected: &[String],
) -> Result<(), &'static str> {
    use c::Operation as Op;
    let mut pending = vec![root];
    let mut checked = BTreeSet::new();
    let mut observed = BTreeSet::new();
    while let Some(function) = pending.pop() {
        if !checked.insert(function.0) {
            continue;
        }
        let body = funcs.get(function.0).ok_or("unknown mount helper")?;
        for instruction in body.blocks.iter().flat_map(|block| &block.instructions) {
            match &instruction.operation {
                Op::Call { function, .. } => pending.push(*function),
                Op::HostCall { capability, .. } => {
                    let cap = caps.get(capability.0).ok_or("unknown mount host")?;
                    if !cap.parameters.iter().copied().all(scalar) || !scalar(cap.result) {
                        return Err("pre-render host would carry an owned or external alias");
                    }
                    observed.insert(cap.name.as_str());
                }
                Op::Copy(_)
                | Op::Record { .. }
                | Op::RecordField { .. }
                | Op::EnumConstruct { .. }
                | Op::StringAsStr(_)
                | Op::Compare { .. }
                | Op::OptionalRecordSome(_)
                | Op::OptionalRecordNone(_) => {}
                Op::Literal(value) if scalar(value.ty()) => {}
                _ => return Err("route or install changes owned model storage"),
            }
        }
    }
    if observed != expected.iter().map(String::as_str).collect() {
        return Err("pre-render hosts differ from the original scalar capabilities");
    }
    Ok(())
}

pub(super) fn check_no_save(
    funcs: &[c::Function],
    apply: c::FunctionId,
    model: c::RecordId,
    expected_renderer: Option<(c::FunctionId, c::FunctionId)>,
) -> Result<(), &'static str> {
    use c::Operation as Op;
    const ERROR: &str =
        "mount apply(false) must pass the original App model directly to first view";
    let body = funcs.get(apply.0).ok_or(ERROR)?;
    let entry = body.blocks.first().ok_or(ERROR)?;
    let [(app, _), (save, c::Type::Bool)] = entry.parameters.as_slice() else {
        return Err(ERROR);
    };
    let c::Terminator::Branch { condition, no, .. } = &entry.terminator else {
        return Err(ERROR);
    };
    if !entry.instructions.is_empty()
        || condition != save
        || no.arguments.as_slice() != [*app, *save]
    {
        return Err(ERROR);
    }
    let no = body.blocks.get(no.target.0).ok_or(ERROR)?;
    let [(app, _), (save, _)] = no.parameters.as_slice() else {
        return Err(ERROR);
    };
    let c::Terminator::Jump(join) = &no.terminator else {
        return Err(ERROR);
    };
    if !no.instructions.is_empty() || join.arguments.as_slice() != [*app, *save, *app] {
        return Err(ERROR);
    }
    let join = body.blocks.get(join.target.0).ok_or(ERROR)?;
    let [_, _, (app, _)] = join.parameters.as_slice() else {
        return Err(ERROR);
    };
    let [take_model, take_editing, render] = join.instructions.as_slice() else {
        return Err(ERROR);
    };
    let Op::Call {
        function,
        arguments,
    } = &render.operation
    else {
        return Err(ERROR);
    };
    if !matches!(take_model.operation, Op::RecordField { record, field: 0 } if record == *app)
        || !matches!(take_editing.operation, Op::RecordField { record, field: 1 } if record == *app)
        || arguments.as_slice() != [take_model.result, take_editing.result]
        || !matches!(join.terminator, c::Terminator::Return(value) if value == render.result)
    {
        return Err(ERROR);
    }
    let render_id = *function;
    let render = funcs.get(render_id.0).ok_or(ERROR)?;
    let render_entry = render.blocks.first().ok_or(ERROR)?;
    let [(model_value, c::Type::Record(actual)), _] = render_entry.parameters.as_slice() else {
        return Err(ERROR);
    };
    let [
        c::Instruction {
            operation: Op::Call {
                function,
                arguments,
            },
            ..
        },
    ] = render_entry.instructions.as_slice()
    else {
        return Err(ERROR);
    };
    if *actual != model
        || expected_renderer.is_some_and(|(render, view)| render != render_id || view != *function)
        || arguments.as_slice() != [*model_value]
        || !funcs
            .get(function.0)
            .is_some_and(|view| view.parameters == [c::Type::Record(model)])
    {
        return Err(ERROR);
    }
    Ok(())
}
