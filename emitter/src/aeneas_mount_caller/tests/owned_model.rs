use super::*;

use std::collections::BTreeSet;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(super) struct FirstRender {
    format: String,
    artifacts: Artifacts,
    mount: String,
    render: String,
    first_view: String,
    route_hosts: Vec<String>,
    install_hosts: Vec<String>,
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
        {
            return Err("first render differs from the owned source premise".into());
        }
        Ok(witness)
    }

    pub(super) fn check(
        &self,
        unit: &c::CompilationUnit,
        mount: c::FunctionId,
        storage: c::FunctionId,
        roles: &MountRoles,
    ) -> Result<(), &'static str> {
        use c::Operation as Op;
        let funcs = unit
            .functions()
            .iter()
            .map(|function| function.ir().clone())
            .collect::<Vec<_>>();
        let caps = unit.host_capabilities();
        let root = &funcs[mount.0];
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
            || !matches!(editing.operation, Op::OptionalU32None)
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
        check_storage(&funcs, caps, storage, mount)?;
        check_scalar_scope(&funcs, caps, roles.route, &self.route_hosts)?;
        check_scalar_scope(&funcs, caps, roles.install, &self.install_hosts)?;
        check_no_save(&funcs, roles.apply, roles.model)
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

pub(super) fn check_storage(
    funcs: &[c::Function],
    caps: &[c::HostCapability],
    storage: c::FunctionId,
    mount: c::FunctionId,
) -> Result<(), &'static str> {
    use c::Operation as Op;
    let range = storage.0..mount.0;
    let bodies = funcs.get(range.clone()).ok_or("unknown storage prefix")?;
    // No owned vector is imported. Its only producers are empty and bounded
    // append. Transport of those immutable values through local records/CFG
    // edges adds neither elements nor a mutable alias.
    for instruction in bodies
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|block| &block.instructions)
    {
        match &instruction.operation {
            Op::Call { function, .. } if range.contains(&function.0) => {}
            Op::HostCall { capability, .. } => {
                let cap = caps.get(capability.0).ok_or("unknown storage host")?;
                let allowed_args = cap
                    .parameters
                    .iter()
                    .all(|ty| scalar(*ty) || matches!(ty, c::Type::WireRecord(_)));
                let allowed_result = scalar(cap.result)
                    || matches!(
                        cap.result,
                        c::Type::OptionalWireRecord(_) | c::Type::WireVector(_)
                    );
                if !allowed_args || !allowed_result {
                    return Err("storage host would carry owned model storage");
                }
            }
            Op::Copy(_)
            | Op::Record { .. }
            | Op::RecordField { .. }
            | Op::RecordUpdate { .. }
            | Op::VectorEmpty(_)
            | Op::VectorAppendWithCapacityTrap { .. }
            | Op::WireVectorLength(_)
            | Op::WireVectorIndex { .. }
            | Op::Cast { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::EnumConstruct { .. }
            | Op::StringAsStr(_)
            | Op::StringFromStr(_)
            | Op::StrTrim(_)
            | Op::StrIsEmpty(_) => {}
            Op::Literal(value) if scalar(value.ty()) => {}
            _ => return Err("storage introduces an unproved owned vector origin"),
        }
    }
    Ok(())
}

pub(super) fn check_no_save(
    funcs: &[c::Function],
    apply: c::FunctionId,
    model: c::RecordId,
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
    let render = funcs.get(function.0).ok_or(ERROR)?;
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
        || arguments.as_slice() != [*model_value]
        || !funcs
            .get(function.0)
            .is_some_and(|view| view.parameters == [c::Type::Record(model)])
    {
        return Err(ERROR);
    }
    Ok(())
}

pub(super) fn refuse_forged_ownership(
    unit: &c::CompilationUnit,
    mount: c::FunctionId,
    storage: c::FunctionId,
    roles: &MountRoles,
) {
    let mut funcs: Vec<_> = unit.functions().iter().map(|f| f.ir().clone()).collect();
    let caps = unit.host_capabilities();
    let mut aliased = caps.to_vec();
    aliased
        .iter_mut()
        .find(|cap| cap.name == "dom_hash")
        .unwrap()
        .parameters
        .push(c::Type::Record(roles.model));
    assert_eq!(
        check_scalar_scope(
            &funcs,
            &aliased,
            roles.route,
            &["dom_hash".into(), "dom_text_eq".into()]
        ),
        Err("pre-render host would carry an owned or external alias")
    );
    let element = unit.records()[roles.model.0]
        .fields
        .iter()
        .find_map(|field| match (&*field.name, field.ty) {
            ("tasks", c::Type::Vector(element)) => Some(element),
            _ => None,
        })
        .unwrap();
    let mut aliased = caps.to_vec();
    let input = aliased
        .iter_mut()
        .find(|cap| cap.name == "dom_read_json")
        .unwrap();
    input.result = c::Type::Vector(element);
    assert_eq!(
        check_storage(&funcs, &aliased, storage, mount),
        Err("storage host would carry owned model storage")
    );

    let route = &funcs[roles.route.0];
    let c::Operation::Call { function, .. } = route
        .blocks
        .last()
        .unwrap()
        .instructions
        .last()
        .unwrap()
        .operation
    else {
        panic!("expected the original filter update");
    };
    let fields = &mut funcs[function.0].blocks[0].instructions;
    let c::Operation::RecordField { field: 0, .. } = fields[0].operation else {
        panic!("expected the original task vector projection");
    };
    fields[0].operation = c::Operation::VectorEmpty(element);
    assert_eq!(
        check_scalar_scope(
            &funcs,
            caps,
            roles.route,
            &["dom_hash".into(), "dom_text_eq".into()]
        ),
        Err("route or install changes owned model storage")
    );

    let c::Terminator::Branch { yes, no, .. } = &mut funcs[roles.apply.0].blocks[0].terminator
    else {
        panic!("expected the original apply conditional");
    };
    no.target = yes.target;
    assert_eq!(
        check_no_save(&funcs, roles.apply, roles.model),
        Err("mount apply(false) must pass the original App model directly to first view")
    );
}
