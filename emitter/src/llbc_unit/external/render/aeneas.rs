//! Bind checked live renderer roles to an Aeneas program's ordinary callees.
use super::{Source, Target, lower};
use crate::{
    aeneas_core::qualified_rust_path,
    compilation::aeneas_live::Registry,
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    llbc_unit::external::event_source::check_renderer,
    scalar_core::{
        CallSignature, RecordContext, fieldless_enums, host_calls, optional_drops, owned_text,
        vectors,
    },
};
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};

const SOURCE: &str = "Aeneas renderer registry differs from the original checked source";

pub(crate) fn append(
    registry: &mut Registry<'_>,
    source: &l::Source,
    bindings: &[u8],
    renderer: &str,
    editing: c::Type,
) -> Result<c::FunctionId, String> {
    let (namespace, _) = renderer.split_once('.').ok_or(SOURCE)?;
    let qualify =
        |path: &[l::PathPart]| qualified_rust_path(namespace, &source.translated.crate_name, path);
    let mut renderers = source.translated.fun_decls.iter().flatten().filter(|decl| {
        decl.item_meta.is_local && qualify(&decl.item_meta.name).as_deref() == Some(renderer)
    });
    let declaration = renderers.next().ok_or(SOURCE)?;
    if renderers.next().is_some() {
        return Err(SOURCE.into());
    }
    let original_type = |id| {
        source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::TypeDeclaration| decl.def_id == id)
    };
    let function_name = |id| {
        let declaration = source
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::Declaration| decl.def_id == id && decl.item_meta.is_local)
            .ok_or(SOURCE)?;
        if let Some(name) = qualify(&declaration.item_meta.name) {
            return Ok(name);
        }
        let [prefix @ .., l::PathPart::Other(impl_path), method] = &declaration.item_meta.name[..]
        else {
            return Err(SOURCE);
        };
        let receiver = declaration
            .src
            .pointer("/InherentImpl/self_ty/Untagged/Adt")
            .ok_or(SOURCE)?;
        let embedded = impl_path
            .pointer("/Impl/Ty/skip_binder/Untagged/Adt")
            .ok_or(SOURCE)?;
        let ty: l::Adt = serde_json::from_value(receiver.clone()).map_err(|_| SOURCE)?;
        let nominal = original_type(ty.id).ok_or(SOURCE)?;
        let Some((_, owner_prefix)) = nominal.item_meta.name.split_last() else {
            return Err(SOURCE);
        };
        let module = |path: &[l::PathPart]| {
            let skip = usize::from(
                path.first().and_then(l::PathPart::ident)
                    == Some(source.translated.crate_name.as_str()),
            );
            path.iter()
                .skip(skip)
                .map(l::PathPart::ident)
                .collect::<Option<Vec<_>>>()
                .map(|parts| parts.join("."))
        };
        if receiver != embedded
            || ty.builtin.is_some()
            || ty.generics.values().any(|args| !args.is_empty())
            || !nominal.item_meta.is_local
            || module(prefix).ok_or(SOURCE)? != module(owner_prefix).ok_or(SOURCE)?
        {
            return Err(SOURCE);
        }
        let typename = qualify(&nominal.item_meta.name).ok_or(SOURCE)?;
        let method = method.ident().ok_or(SOURCE)?;
        Ok(format!("{typename}.{method}"))
    };

    let approved = llbc_host_capabilities::resolve(source, bindings)?;
    let option = l::option_schema::identify(source)?;
    let mut records = RecordContext {
        shared_profile: Some(registry.profile),
        option_declaration: option.and_then(original_type),
        option_drops: optional_drops::Intrinsics::identify(source, option)?,
        vectors: vectors::Intrinsics::identify(source)?,
        owned_text: owned_text::Intrinsics::identify(source)?,
        enums: fieldless_enums::Enums::identify(source),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        host_regions: approved
            .iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    let witness = check_renderer(source, declaration, &records, &approved)?;
    let roles = witness.view.roles();
    let row = &witness.rows.update;
    for nominal in [roles.model, roles.task, witness.header.element] {
        let original = original_type(nominal).ok_or(SOURCE)?;
        let name = qualify(&original.item_meta.name).ok_or(SOURCE)?;
        let id = *registry.record_ids.get(&name).ok_or(SOURCE)?;
        let actual = registry.program.records.get(id.0).ok_or(SOURCE)?;
        let l::RecordKind::Struct(fields) =
            serde_json::from_value(original.kind.clone()).map_err(|_| SOURCE)?;
        if registry
            .record_ids
            .values()
            .filter(|candidate| **candidate == id)
            .count()
            != 1
            || !fields
                .iter()
                .map(|field| &field.name)
                .eq(actual.fields.iter().map(|field| &field.name))
        {
            return Err(SOURCE.into());
        }
        records.ids.insert(nominal, id);
    }
    let filter = roles.filter_type;
    let filter_name =
        qualify(&original_type(filter).ok_or(SOURCE)?.item_meta.name).ok_or(SOURCE)?;
    let target = *registry.enum_ids.get(&filter_name).ok_or(SOURCE)?;
    if registry
        .enum_ids
        .values()
        .filter(|id| **id == target)
        .count()
        != 1
    {
        return Err(SOURCE.into());
    }
    records.enums.layouts = registry.program.enums.clone();
    records.enums.bind_existing(filter, target)?;
    records.layouts = registry.program.records.clone();

    let header = &witness.header;
    let original = &witness.reconcile;
    let mut seen = BTreeSet::new();
    let calls = [
        header.required.declaration,
        header.required.optional_helper,
        witness.tail.finish.declaration,
        row.child.declaration,
        original.item_id.site.declaration,
        original.append.site.declaration,
        original.insert_before.site.declaration,
        original.skip_next.site.declaration,
        original.remove.site.declaration,
    ]
    .into_iter()
    .map(|id| {
        let name = function_name(id)?;
        let function = *registry
            .declarations
            .get(&name)
            .ok_or_else(|| format!("Aeneas renderer needs its checked original helper {name}"))?;
        let body = registry.program.functions.get(function.0).ok_or(SOURCE)?;
        if !seen.insert(function.0) {
            return Err(SOURCE.into());
        }
        Ok((
            id,
            CallSignature {
                function,
                parameters: body.parameters.clone(),
                result: body.result,
            },
        ))
    })
    .collect::<Result<BTreeMap<_, _>, String>>()?;
    let new = &witness.rows.new;
    for id in [
        header.hidden[0].host,
        header.hidden[1].host,
        header.hidden[2].host,
        header.toggle.host,
        header.number.host,
        header.suffix.host,
        header.filters.set_attribute_host,
        header.list.host,
        new.create.host,
        new.set_id.host,
        new.set_markup.host,
        row.class.host,
        row.checked.host,
        row.label_text.host,
        row.edit_value.host,
        row.focus.host,
    ] {
        let host = approved
            .iter()
            .find(|host| host.declaration == id)
            .ok_or(SOURCE)?;
        records
            .host_signatures
            .insert(id, ordinary_target(registry, host)?);
    }

    let initial_functions = registry.program.functions.len();
    let initial_capabilities = registry.capabilities.len();
    let mut abi = registry.targets.external.clone().unwrap_or(c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    });
    let result = lower(
        Source {
            view: &witness.view,
            header: &witness.header,
            tail: &witness.tail,
            producers: &witness.rows,
            reconcile: &witness.reconcile,
        },
        editing,
        Target {
            records: &records,
            calls: &calls,
            functions: &mut registry.program.functions,
            capabilities: &mut registry.capabilities,
            abi: &mut abi,
        },
    );
    if result.is_ok() {
        registry.targets.external = Some(abi);
    } else {
        registry.program.functions.truncate(initial_functions);
        registry.capabilities.truncate(initial_capabilities);
    }
    result
}

fn ordinary_target(
    registry: &Registry<'_>,
    source: &ResolvedCapability,
) -> Result<host_calls::HostSignature, String> {
    let same = |binding: &crate::compilation::HostMapping| {
        (binding.specifier == source.target_module && binding.exported_name == source.target_export)
            || registry
                .capabilities
                .get(binding.capability.0)
                .is_some_and(|cap| cap.name == source.symbol)
    };
    let mut found = registry
        .targets
        .imports
        .iter()
        .filter(|binding| same(binding));
    let binding = found.next().ok_or(SOURCE)?;
    let id = binding.capability;
    let cap = registry.capabilities.get(id.0).ok_or(SOURCE)?;
    if found.next().is_some()
        || cap.name != source.symbol
        || binding.specifier != source.target_module
        || binding.exported_name != source.target_export
        || registry
            .targets
            .owned_imports
            .iter()
            .chain(&registry.targets.wire_imports)
            .any(same)
        || registry
            .targets
            .wire_fields
            .iter()
            .any(|field| field.capability == id)
        || registry
            .targets
            .external
            .as_ref()
            .is_some_and(|abi| abi.effect(id).is_some())
    {
        return Err(SOURCE.into());
    }
    Ok(host_calls::HostSignature {
        capability: id,
        parameters: cap.parameters.clone(),
        result: cap.result,
    })
}
