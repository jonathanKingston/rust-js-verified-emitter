//! Join the certified Aeneas edit roles to the existing checked Core operations.
use super::{Graph, Result, check, target::pass_boolean};
use crate::{
    aeneas_core::{lower_ordinary_event_hosts, qualified_rust_declaration, qualified_rust_path},
    aeneas_drain::SourceFiles,
    aeneas_finish_keyboard::{EditDependencies, FinishRole},
    compilation::aeneas_live::{Registry, enroll_ordinary_imports, resolve_ordinary_host},
    external_core::{Effects, RW, U32},
    llbc as l, llbc_host_capabilities,
    llbc_unit::external::edits,
};
use core_ir as c;
use std::collections::BTreeMap;

const SOURCE: &str =
    "Aeneas edit event support differs from the original checked selector or live binding";

pub(crate) fn append_finish_keyboard(
    root: l::Id,
    role: &FinishRole,
    hosts: &[u8],
    edit: EditDependencies<'_, '_>,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<[c::FunctionId; 2]> {
    let file: l::Source = serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let approved = llbc_host_capabilities::resolve(&file, files.bindings)?;
    let context = crate::llbc_unit::source_records(&file, registry.profile, &approved, true)?;
    let graph = Graph::new(&file)?;
    let source = check(&file, graph.get(root)?, &context, &approved)?;
    let focus = &source.arms.finish;
    let keyboard = &source.arms.keyboard;
    let focus_source = focus.checked.source();
    let key_source = keyboard.checked.source();
    let helpers = &source.arms.helpers;
    let (namespace, _) = role.root.split_once('.').ok_or(SOURCE)?;
    let name =
        |path: &[l::PathPart]| qualified_rust_path(namespace, &file.translated.crate_name, path);
    if focus.tag != role.focus_tag
        || keyboard.tag != role.key_tag
        || focus.literal != Some(role.save_on_focus_out)
        || !role.save_on_focus_out
        || focus_source.selector != role.edit_selector
        || key_source.selector != role.edit_selector
        || key_source.keys != role.keys
        || key_source.finish != focus.declaration
        || focus_source.target_id != helpers.target_id
        || key_source.matches != helpers.matches
        || focus_source.edit != source.arms.mutations.model_title.editor
        || focus_source.apply != source.apply_declaration
    {
        return Err(SOURCE.into());
    }
    for (id, expected) in [
        (focus.declaration, &role.finish),
        (keyboard.declaration, &role.keyboard),
        (helpers.target_id, &role.target),
        (helpers.matches, &role.matches),
        (focus_source.edit, &role.edit),
        (focus_source.apply, &role.apply),
        (focus_source.value_host, &role.value_host),
        (key_source.key_host, &role.key_host),
        (key_source.compare_host, &role.compare_host),
        (key_source.prevent_host, &role.prevent_host),
    ] {
        if name(&graph.get(id)?.item_meta.name).as_deref() != Some(expected.as_str()) {
            return Err(SOURCE.into());
        }
    }
    // The inherent closest method and its zero/optional decoder were checked
    // and enrolled once by the original Change helper bundle.
    if qualified_rust_declaration(namespace, &file, helpers.closest).as_deref()
        != Some(&role.closest)
    {
        return Err(SOURCE.into());
    }
    let layout = edit.apply.live_layout(registry)?;
    if layout.editing_field != focus_source.editing_field
        || layout.editing_field != key_source.editing_field
        || layout.model_field != focus_source.model_field
    {
        return Err(SOURCE.into());
    }
    let live = edit.borrowed.resolve_registry_target(
        files,
        (layout.app, layout.model, layout.model_field),
        registry,
    )?;
    let nominal = |id| {
        let name = file
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::TypeDeclaration| decl.def_id == id)
            .and_then(|decl| name(&decl.item_meta.name))
            .ok_or(SOURCE)?;
        registry.record_ids.get(&name).copied().ok_or(SOURCE)
    };
    let prefix = &source.dispatch.prefix;
    let event = nominal(prefix.event_nominal)?;
    let element = nominal(source.header.element)?;
    if nominal(prefix.record)? != layout.app || nominal(source.view.roles().model)? != layout.model
    {
        return Err(SOURCE.into());
    }
    let event_ty = c::Type::Record(event);
    let callee = |name: &str, inputs: &[c::Type], output| {
        let id = *registry.declarations.get(name).ok_or(SOURCE)?;
        if registry
            .program
            .functions
            .get(id.0)
            .is_none_or(|body| body.parameters != inputs || body.result != output)
        {
            return Err(SOURCE);
        }
        Ok(id)
    };
    let target = callee(
        &role.target,
        &[event_ty],
        c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
    )?;
    let matched = callee(&role.matches, &[event_ty, c::Type::Str], c::Type::Bool)?;
    let closest = callee(
        &role.closest,
        &[event_ty, c::Type::Str],
        c::Type::OptionalRecord(element),
    )?;
    let [key, compare, prevent] = keyboard.checked.leaves();
    let [construct, key, compare, prevent] = [prefix.constructor, key, compare, prevent]
        .map(|id| qualified_rust_declaration(namespace, &file, id).ok_or(SOURCE));
    let event_name = file
        .translated
        .type_decls
        .get(prefix.event_nominal)
        .and_then(Option::as_ref)
        .filter(|decl| decl.def_id == prefix.event_nominal)
        .and_then(|decl| name(&decl.item_meta.name))
        .ok_or(SOURCE)?;
    let (caps, targets) = lower_ordinary_event_hosts(
        hosts,
        files,
        namespace,
        &[construct?, key?, compare?, prevent?],
        &[event_name],
    )?;
    let expected = [
        key_source.key_host,
        key_source.compare_host,
        key_source.prevent_host,
    ]
    .map(|id| {
        approved
            .iter()
            .find(|host| host.declaration == id)
            .ok_or(SOURCE)
    });
    let [key, compare, prevent] = expected;
    let expected = [key?, compare?, prevent?];
    if caps.len() != 3
        || targets.imports.len() != 3
        || !targets.owned_imports.is_empty()
        || !targets.wire_imports.is_empty()
        || !targets.wire_fields.is_empty()
        || targets.external.is_some()
    {
        return Err(SOURCE.into());
    }
    let mut original = Vec::with_capacity(3);
    for (slot, cap) in caps.iter().enumerate() {
        let recorded = targets
            .imports
            .iter()
            .find(|item| item.capability.0 == slot)
            .ok_or(SOURCE)?;
        let approved = expected
            .iter()
            .find(|host| host.symbol == cap.name)
            .ok_or(SOURCE)?;
        if recorded.specifier != approved.target_module
            || recorded.exported_name != approved.target_export
        {
            return Err(SOURCE.into());
        }
        original.push(approved.declaration);
    }
    let mapped = enroll_ordinary_imports(registry, caps, &targets.imports)?;
    let mut ordinary = original.into_iter().zip(mapped).collect::<BTreeMap<_, _>>();
    let value = approved
        .iter()
        .find(|host| host.declaration == focus_source.value_host)
        .ok_or(SOURCE)?;
    let value = resolve_ordinary_host(
        &registry.targets,
        &registry.capabilities,
        registry.targets.external.as_ref().ok_or(SOURCE)?,
        (&value.target_module, &value.target_export),
        &c::HostCapability {
            name: value.symbol.clone(),
            parameters: vec![U32],
            result: c::Type::String,
        },
    )?;
    ordinary.insert(focus_source.value_host, value.capability);
    let layouts = BTreeMap::from([
        (prefix.record, layout.app),
        (prefix.event_nominal, event),
        (source.view.roles().model, layout.model),
        (source.header.element, element),
    ]);
    let title = edit.title.append_to(registry, files, edit.apply)?;
    let mut callees = BTreeMap::from([
        (helpers.target_id, target),
        (helpers.matches, matched),
        (helpers.closest, closest),
        (focus_source.edit, title),
        (source.apply_declaration, live),
    ]);
    let first = registry.program.functions.len();
    let finish = c::FunctionId(first);
    let focus_id = c::FunctionId(first + 1);
    let keyboard_id = c::FunctionId(first + 2);
    let mut abi = registry.targets.external.clone().ok_or(SOURCE)?;
    let finish_body = edits::lower_finish(
        &focus.checked,
        &edits::Bindings {
            layouts: &layouts,
            ordinary: &ordinary,
            callees: &callees,
        },
        &mut Effects {
            function: finish,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    )?;
    callees.insert(focus.declaration, finish);
    let keyboard_body = edits::lower_keyboard(
        &keyboard.checked,
        &edits::Bindings {
            layouts: &layouts,
            ordinary: &ordinary,
            callees: &callees,
        },
        &mut Effects {
            function: keyboard_id,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    )?;
    let focus_body = pass_boolean(
        [
            c::Type::External(c::ExternalType::Record {
                record: layout.app,
                access: RW,
            }),
            event_ty,
        ],
        finish,
        role.save_on_focus_out,
    );
    registry
        .program
        .functions
        .extend([finish_body, focus_body, keyboard_body]);
    registry.targets.external = Some(abi);
    Ok([focus_id, keyboard_id])
}
