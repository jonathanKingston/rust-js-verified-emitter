//! Bind the original begin_edit proof to the shared checked edit operation.
use super::{Graph, Result, check};
use crate::{
    aeneas_change_apply::RegistryApply,
    aeneas_core::qualified_rust_path,
    aeneas_double_click::{APPLY, EDIT, MATCHES, TARGET, exact_edit_schedule},
    aeneas_drain::SourceFiles,
    compilation::aeneas_live::Registry,
    external_core::Effects,
    llbc as l, llbc_host_capabilities,
    llbc_unit::external::edits,
};
use core_ir as c;
use serde_json::{Value, json};
use std::collections::BTreeMap;

const SOURCE: &str = "DoubleClick requires the original selector, edit and borrowed Apply schedule";

pub(crate) fn append_double_click(
    root: l::Id,
    tag: u32,
    doc: &Value,
    body: &Value,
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
    let begin = &source.arms.begin;
    let edit = begin.checked.source();
    let prefix = &source.dispatch.prefix;
    if begin.tag != tag
        || source.arms.helpers.matches != edit.matches
        || source.arms.helpers.target_id != edit.target_id
        || source.apply_declaration != edit.apply
        || source.apply.render_editing.field != edit.editing_field
    {
        return Err(SOURCE.into());
    }
    let qualified = |path: &[l::PathPart]| {
        qualified_rust_path("TodoMvcModel", &original.translated.crate_name, path)
    };
    for (id, expected) in [
        (begin.declaration, EDIT),
        (edit.matches, MATCHES),
        (edit.target_id, TARGET),
        (edit.apply, APPLY),
    ] {
        if qualified(&graph.get(id)?.item_meta.name).as_deref() != Some(expected) {
            return Err(SOURCE.into());
        }
    }
    let nominal = |id: l::Id| {
        original
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == id)
            .and_then(|decl| qualified(&decl.item_meta.name))
            .ok_or(SOURCE)
    };
    let app_name = nominal(prefix.record)?;
    let event_name = nominal(prefix.event_nominal)?;
    let model_name = nominal(source.view.roles().model)?;
    let record = |name: &str| {
        let id = *registry.record_ids.get(name).ok_or(SOURCE)?;
        if registry
            .record_ids
            .values()
            .filter(|&&value| value == id)
            .count()
            != 1
        {
            return Err(SOURCE);
        }
        Ok(id)
    };
    let app = record(&app_name)?;
    let event = record(&event_name)?;
    let model = record(&model_name)?;
    let model_field = source.apply.render_model.field;
    let fields = &registry.program.records.get(app.0).ok_or(SOURCE)?.fields;
    if fields
        .get(model_field)
        .is_none_or(|field| field.ty != c::Type::Record(model))
        || fields
            .get(edit.editing_field)
            .is_none_or(|field| field.ty != c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
    {
        return Err(SOURCE.into());
    }
    check_body(
        doc,
        body,
        [&app_name, &event_name, &model_name],
        [model_field, edit.editing_field],
        &edit.selector,
    )?;
    let matched = *registry.declarations.get(MATCHES).ok_or(SOURCE)?;
    let target = *registry.declarations.get(TARGET).ok_or(SOURCE)?;
    let live = apply.resolve_registry_target(files, (app, model, model_field), registry)?;
    let event_ty = c::Type::Record(event);
    for (id, parameters, result) in [
        (matched, &[event_ty, c::Type::Str][..], c::Type::Bool),
        (
            target,
            &[event_ty][..],
            c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
        ),
    ] {
        if registry
            .program
            .functions
            .get(id.0)
            .is_none_or(|function| function.parameters != parameters || function.result != result)
        {
            return Err(SOURCE.into());
        }
    }
    let layouts = BTreeMap::from([(prefix.record, app), (prefix.event_nominal, event)]);
    let callees = BTreeMap::from([
        (edit.matches, matched),
        (edit.target_id, target),
        (edit.apply, live),
    ]);
    let mut abi = registry.targets.external.clone().ok_or(SOURCE)?;
    let function = c::FunctionId(registry.program.functions.len());
    let count = registry.capabilities.len();
    let handler = edits::lower_begin(
        &begin.checked,
        &edits::Bindings {
            layouts: &layouts,
            callees: &callees,
            ordinary: &BTreeMap::new(),
        },
        &mut Effects {
            function,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    )
    .inspect_err(|_| registry.capabilities.truncate(count))?;
    registry.program.functions.push(handler);
    registry.targets.external = Some(abi);
    Ok(function)
}

fn check_body(
    doc: &Value,
    body: &Value,
    [app_name, event_name, model_name]: [&str; 3],
    [model, editing]: [usize; 2],
    selector: &str,
) -> Result<()> {
    let entry = &doc["functions"][0];
    let [self_ty, event_ty] = entry["parameters"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(SOURCE)?
    else {
        return Err(SOURCE.into());
    };
    let index = |value: &Value| {
        usize::try_from(value["record"].as_u64().ok_or(SOURCE)?).map_err(|_| SOURCE)
    };
    let app = index(self_ty)?;
    let event = index(event_ty)?;
    let fields = doc["records"][app]["fields"].as_array().ok_or(SOURCE)?;
    let model_nominal = index(&fields.get(model).ok_or(SOURCE)?["ty"])?;
    let listeners = fields
        .iter()
        .position(|field| field["name"] == "listeners")
        .ok_or(SOURCE)?;
    if entry["name"] != EDIT
        || entry["body"] != *body
        || entry["result"] != *self_ty
        || doc["records"][app]["name"] != app_name
        || doc["records"][event]["name"] != event_name
        || doc["records"][model_nominal]["name"] != model_name
        || fields.get(editing) != Some(&json!({"name": "editing", "ty": "optional_u32"}))
        || !exact_edit_schedule(body, app, model, listeners, selector)
    {
        return Err(SOURCE.into());
    }
    Ok(())
}
