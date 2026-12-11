//! Bind the original Aeneas hash routing to the checked live App schedule.
use crate::{
    aeneas_apply::CheckedApply,
    aeneas_change_apply::RegistryApply,
    aeneas_core::qualified_rust_path,
    aeneas_drain::{LayoutTables, SourceFiles},
    aeneas_event_prefix::{Arm, BoundArm, CheckedDispatch, Role},
    aeneas_restore_prefix::Artifacts,
    compilation::aeneas_live::Registry,
    external_core::Effects,
    llbc as l, llbc_host_capabilities,
    llbc_unit::{LinkedHashChange, LiveHashChangeSite, check_hash_change_site},
};
use core_ir as c;
use serde::Deserialize;

const SOURCE: &str = "Aeneas HashChange differs from the original source or live routing bindings";

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    artifacts: Artifacts,
    tag: u32,
    root: String,
    route: String,
    apply: String,
    hash: String,
    compare: String,
    filter: String,
    labels: [String; 2],
    values: [u32; 3],
}

pub struct CheckedHashChange<'a> {
    plan: Witness,
    arm: &'a Arm,
    dispatch: &'a CheckedDispatch,
    apply: &'a CheckedApply,
    source: LiveHashChangeSite,
}

pub fn prepare<'a>(
    input: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
    dispatch: &'a CheckedDispatch,
    apply: &'a CheckedApply,
) -> Result<CheckedHashChange<'a>, String> {
    if input != trusted_replay {
        return Err("Aeneas HashChange requires the independently replayed exact source".into());
    }
    let plan: Witness = serde_json::from_slice(input).map_err(|error| error.to_string())?;
    let arm = dispatch
        .arms()
        .iter()
        .find(|arm| arm.tag == plan.tag)
        .ok_or(SOURCE)?;
    if plan.format != "aeneas-live-hash-change-v1"
        || !plan.artifacts.matches(files)
        || plan.root != dispatch.declaration()
        || !apply.matches_source(files)
        || plan.apply != apply.declaration()
        || !matches!(&arm.role, Role::Inline { calls } if calls.iter().map(String::as_str).eq([plan.route.as_str(), plan.apply.as_str()]))
    {
        return Err(SOURCE.into());
    }

    let file: l::Source = serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let approved = llbc_host_capabilities::resolve(&file, files.bindings)?;
    let source = check_hash_change_site(&file, dispatch.source_id(files)?, plan.tag, &approved)?;
    let (module, _) = plan.root.split_once('.').ok_or(SOURCE)?;
    let qualified =
        |meta: &l::ItemMeta| qualified_rust_path(module, &file.translated.crate_name, &meta.name);
    let declaration = |id| {
        file.translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::Declaration| decl.def_id == id && decl.item_meta.is_local)
    };
    let naming = |id| declaration(id).and_then(|decl| qualified(&decl.item_meta));
    let witness_host = |name: &str, host| {
        file.translated.fun_decls.iter().flatten().any(|decl| {
            decl.item_meta.is_local
                && qualified(&decl.item_meta).as_deref() == Some(name)
                && decl
                    .body
                    .pointer("/Structured/body/statements")
                    .and_then(serde_json::Value::as_array)
                    .is_some_and(|statements| {
                        let callees = statements.iter().filter_map(|step| {
                            step.pointer("/kind/Call/call/func/Regular/kind/Fun")
                                .and_then(serde_json::Value::as_u64)
                        });
                        callees.eq([u64::try_from(host).unwrap()])
                    })
        })
    };
    let route = &source.sites.routing;
    let filter = file
        .translated
        .type_decls
        .get(route.enum_type)
        .and_then(Option::as_ref)
        .filter(|decl| decl.def_id == route.enum_type && decl.item_meta.is_local)
        .and_then(|decl| qualified(&decl.item_meta));
    if naming(source.route).as_deref() != Some(&plan.route)
        || naming(source.apply).as_deref() != Some(&plan.apply)
        || filter.as_deref() != Some(&plan.filter)
        || route.labels != plan.labels
        || route.values != plan.values
        || route.comparison_hosts[0] != route.comparison_hosts[1]
        || !witness_host(&plan.hash, route.producer_host)
        || !witness_host(&plan.compare, route.comparison_hosts[0])
    {
        return Err(SOURCE.into());
    }
    Ok(CheckedHashChange {
        plan,
        arm,
        dispatch,
        apply,
        source,
    })
}

impl<'a> CheckedHashChange<'a> {
    pub fn append_with_live_apply(
        &self,
        registry: &mut Registry<'_>,
        apply: &RegistryApply,
        files: SourceFiles<'_>,
    ) -> Result<BoundArm<'a>, String> {
        if !self.plan.artifacts.matches(files) {
            return Err(SOURCE.into());
        }
        let layout = self.apply.live_layout(registry)?;
        let target = apply.resolve_registry_target(
            files,
            (layout.app, layout.model, layout.model_field),
            registry,
        )?;
        self.append_to(registry, target)
    }

    /// Keep the previously captured Model across the real Aeneas hash calls,
    /// then reuse the live Apply on the current App.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        apply: c::FunctionId,
    ) -> Result<BoundArm<'a>, String> {
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let (app, event) = self.dispatch.resolve_layouts(&layouts)?;
        let parent = self.apply.live_layout(registry)?;
        let filter = *registry.enum_ids.get(&self.plan.filter).ok_or(SOURCE)?;
        let model = registry.program.records.get(parent.model.0).ok_or(SOURCE)?;
        let schema = registry.program.enums.get(filter.0).ok_or(SOURCE)?;
        if parent.app != app
            || parent.editing_field != self.source.sites.clear_field
            || parent.model_field != self.source.sites.model_field
            || model
                .fields
                .get(self.source.sites.routing.filter)
                .map(|field| field.ty)
                != Some(c::Type::Enum(filter))
            || !self
                .plan
                .values
                .iter()
                .all(|tag| schema.discriminants.contains(tag))
        {
            return Err(SOURCE.into());
        }
        let hash = *registry.declarations.get(&self.plan.hash).ok_or(SOURCE)?;
        let compare = *registry
            .declarations
            .get(&self.plan.compare)
            .ok_or(SOURCE)?;
        let abi = registry.targets.external.as_mut().ok_or(SOURCE)?;
        for (id, parameters, expected) in [
            (hash, &[][..], c::Type::String),
            (compare, &[c::Type::Str; 2][..], c::Type::Bool),
            (
                apply,
                &[parent.app_type(), c::Type::Bool][..],
                c::Type::Unit,
            ),
        ] {
            if abi.roots.contains(&id)
                || registry
                    .program
                    .functions
                    .get(id.0)
                    .is_none_or(|body| body.parameters != parameters || body.result != expected)
            {
                return Err(SOURCE.into());
            }
        }
        let route = c::FunctionId(registry.program.functions.len());
        let linked = LinkedHashChange {
            app,
            event,
            model: parent.model,
            filter,
            hash,
            compare,
            apply,
        };
        let bodies = self.source.lower(
            linked,
            &mut Effects {
                function: route,
                capabilities: &mut registry.capabilities,
                abi,
            },
        );
        registry.program.functions.extend(bodies);
        Ok(BoundArm {
            source: self.arm,
            function: c::FunctionId(route.0 + 1),
        })
    }
}

#[cfg(test)]
mod tests;
