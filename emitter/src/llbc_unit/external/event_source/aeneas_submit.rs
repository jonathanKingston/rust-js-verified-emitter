//! Link the original Submit caller to checked Aeneas hosts and live effects.
use super::{Graph, Result, check};
use crate::{
    aeneas_change_apply::RegistryApply,
    aeneas_core::{lower_ordinary_event_hosts, qualified_rust_declaration, qualified_rust_path},
    aeneas_drain::SourceFiles,
    aeneas_submit::SubmitRole,
    compilation::aeneas_live::{Registry, enroll_ordinary_imports, resolve_ordinary_host},
    external_core::{Effects, U32},
    llbc as l, llbc_host_capabilities,
    llbc_unit::external::{model_append, submit},
};
use core_ir as c;
use std::collections::BTreeMap;

const SOURCE: &str =
    "Submit requires the original query, captured Model and append/Apply source roles";

pub(crate) fn append_submit(
    root: l::Id,
    tag: u32,
    role: &SubmitRole,
    host_witness: &[u8],
    apply: &RegistryApply,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<c::FunctionId> {
    let original: l::Source =
        serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let approved = llbc_host_capabilities::resolve(&original, files.bindings)?;
    let context = crate::llbc_unit::source_records(&original, registry.profile, &approved, true)?;
    let graph = Graph::new(&original)?;
    let source = check(&original, graph.get(root)?, &context, &approved)?;
    let submit = &source.arms.submit;
    let sites = &submit.checked.source;
    let prefix = &source.dispatch.prefix;
    let (namespace, _) = role.root.split_once('.').ok_or(SOURCE)?;
    let name = |path: &[l::PathPart]| {
        qualified_rust_path(namespace, &original.translated.crate_name, path)
    };
    let nominal = |id: l::Id| {
        let declaration = original.translated.type_decls.get(id)?.as_ref()?;
        if declaration.def_id != id {
            return None;
        }
        name(&declaration.item_meta.name)
    };
    let selected = source.view.roles();
    if tag != submit.tag
        || submit.checked.selector().as_bytes() != role.selector
        || nominal(prefix.record).as_deref() != Some(role.app.as_str())
        || nominal(selected.model).as_deref() != Some(role.model.as_str())
        || nominal(selected.task).as_deref() != Some(role.row.as_str())
        || sites.required.function != source.header.required.declaration
        || sites.apply.function != source.apply_declaration
    {
        return Err(SOURCE.into());
    }
    let prevent = sites.prevent.host.ok_or(SOURCE)?;
    let value = sites.value.host.ok_or(SOURCE)?;
    let clear = sites.clear.host.ok_or(SOURCE)?;
    let required = &source.header.required;
    for (id, expected) in [
        (submit.declaration, &role.caller),
        (prevent, &role.prevent),
        (sites.required.function, &role.required),
        (required.query_host, &role.query),
        (value, &role.value),
        (sites.append_callee, &role.append),
        (clear, &role.clear),
        (sites.apply.function, &role.apply),
    ] {
        if name(&graph.get(id)?.item_meta.name).as_deref() != Some(expected.as_str()) {
            return Err(SOURCE.into());
        }
    }
    let layouts = original
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            let name = name(&decl.item_meta.name)?;
            let id = *registry.record_ids.get(&name)?;
            Some((decl.def_id, id))
        })
        .collect::<BTreeMap<_, _>>();
    let record = |id| layouts.get(&id).copied().ok_or(SOURCE);
    let app = record(prefix.record)?;
    let model = record(selected.model)?;
    let row = record(selected.task)?;
    if registry
        .program
        .records
        .get(app.0)
        .and_then(|layout| layout.fields.get(sites.reservation.field))
        .is_none_or(|field| field.ty != c::Type::Record(model))
        || registry
            .program
            .records
            .get(model.0)
            .and_then(|layout| layout.fields.get(sites.append.vector_field))
            .is_none_or(|field| field.ty != c::Type::Vector(c::VectorElement::Record(row)))
    {
        return Err(SOURCE.into());
    }
    let required_id = registry
        .declarations
        .get(&role.required)
        .copied()
        .ok_or(SOURCE)?;
    let apply =
        apply.resolve_registry_target(files, (app, model, sites.reservation.field), registry)?;
    let mut abi = registry.targets.external.clone().ok_or(SOURCE)?;
    let query = approved
        .iter()
        .find(|host| host.declaration == required.query_host)
        .ok_or(SOURCE)?;
    let query = resolve_ordinary_host(
        &registry.targets,
        &registry.capabilities,
        &abi,
        (&query.target_module, &query.target_export),
        &c::HostCapability {
            name: query.symbol.clone(),
            parameters: vec![U32, c::Type::Str],
            result: U32,
        },
    )?
    .capability;
    let query_name = name(&graph.get(required.query_wrapper)?.item_meta.name).ok_or(SOURCE)?;
    let query_function = *registry.declarations.get(&query_name).ok_or(SOURCE)?;
    check_query(
        registry,
        required_id,
        query_function,
        query,
        record(source.header.element)?,
    )?;
    let roots = [
        sites.prevent.function,
        sites.value.function,
        sites.clear.function,
    ]
    .map(|id| qualified_rust_declaration(namespace, &original, id).ok_or(SOURCE));
    let [prevent_fn, value_fn, clear_fn] = roots;
    let (caps, targets) = lower_ordinary_event_hosts(
        host_witness,
        files,
        namespace,
        &[prevent_fn?, value_fn?, clear_fn?],
        &[
            nominal(prefix.event_nominal).ok_or(SOURCE)?,
            nominal(source.header.element).ok_or(SOURCE)?,
        ],
    )?;
    let expected = [prevent, value, clear].map(|id| {
        approved
            .iter()
            .find(|host| host.declaration == id)
            .ok_or(SOURCE)
    });
    let [prevent_target, value_target, clear_target] = expected;
    let expected = [prevent_target?, value_target?, clear_target?];
    if caps.len() != 3
        || targets.imports.len() != 3
        || !targets.owned_imports.is_empty()
        || !targets.wire_imports.is_empty()
        || !targets.wire_fields.is_empty()
        || targets.external.is_some()
    {
        return Err(SOURCE.into());
    }
    let mut original_hosts = Vec::with_capacity(3);
    for (index, capability) in caps.iter().enumerate() {
        let mapping = targets
            .imports
            .iter()
            .find(|host| host.capability.0 == index)
            .ok_or(SOURCE)?;
        let bound = expected
            .iter()
            .find(|host| host.symbol == capability.name)
            .ok_or(SOURCE)?;
        if mapping.specifier != bound.target_module || mapping.exported_name != bound.target_export
        {
            return Err(SOURCE.into());
        }
        original_hosts.push(bound.declaration);
    }
    let imported = enroll_ordinary_imports(registry, caps, &targets.imports)?;
    let ordinary = original_hosts.into_iter().zip(imported).collect();
    let append = c::FunctionId(registry.program.functions.len());
    let arm = c::FunctionId(append.0 + 1);
    let append_body = model_append::lower(
        &sites.append,
        model,
        row,
        &mut Effects {
            function: append,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    );
    let callees = BTreeMap::from([
        (sites.required.function, required_id),
        (sites.append_callee, append),
        (sites.apply.function, apply),
    ]);
    let arm_body = submit::lower(
        &submit.checked,
        &layouts,
        &ordinary,
        &callees,
        &mut Effects {
            function: arm,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    )?;
    registry.program.functions.extend([append_body, arm_body]);
    registry.targets.external = Some(abi);
    Ok(arm)
}

fn check_query(
    registry: &Registry<'_>,
    required: c::FunctionId,
    query: c::FunctionId,
    host: c::HostCapabilityId,
    element: c::RecordId,
) -> Result<()> {
    let get = |id: c::FunctionId| registry.program.functions.get(id.0).ok_or(SOURCE);
    let required = get(required)?;
    let body = get(query)?;
    if required.parameters != [c::Type::Str]
        || required.result != c::Type::Record(element)
        || body.parameters != [c::Type::Str]
        || body.result != c::Type::OptionalRecord(element)
    {
        return Err(SOURCE.into());
    }
    let calls = required
        .blocks
        .iter()
        .flat_map(|block| &block.instructions)
        .filter_map(|step| match step.operation {
            c::Operation::Call { function, .. } => Some(function),
            _ => None,
        });
    if !calls.eq([query]) {
        return Err(SOURCE.into());
    }
    let [entry, ..] = body.blocks.as_slice() else {
        return Err(SOURCE.into());
    };
    let [literal, call, ..] = entry.instructions.as_slice() else {
        return Err(SOURCE.into());
    };
    let [(selector, c::Type::Str)] = entry.parameters.as_slice() else {
        return Err(SOURCE.into());
    };
    if !matches!(
        literal.operation,
        c::Operation::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 0
        })
    ) || !matches!(&call.operation, c::Operation::HostCall { capability, arguments }
            if *capability == host && arguments == &[literal.result, *selector])
    {
        return Err(SOURCE.into());
    }
    Ok(())
}
