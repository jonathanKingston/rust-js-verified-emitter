//! Join the exact Aeneas Click arm to shared live removal and Apply.
use crate::{
    aeneas_apply::CheckedApply,
    aeneas_change_apply::RegistryApply,
    aeneas_core::qualified_rust_path,
    aeneas_drain::{LayoutTables, SourceFiles},
    aeneas_event_prefix::{Arm, BoundArm, CheckedDispatch, Role},
    aeneas_indexed_removal::{CheckedIndexedRemoval, LinkedRemoval},
    aeneas_restore_prefix::Artifacts,
    aeneas_set_all,
    compilation::aeneas_live::Registry,
    external_core::{Effects, RW, U32},
    llbc as l, llbc_host_capabilities,
    llbc_unit::{LiveClickSite, check_click_site},
};
use core_ir as c;
use serde::Deserialize;
use std::collections::BTreeMap;

const SOURCE: &str = "Aeneas Click differs from its original checked call sites or live bindings";

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Witness {
    format: String,
    artifacts: Artifacts,
    tag: u32,
    root: String,
    caller: String,
    matches: String,
    target_id: String,
    clear: String,
    remove: String,
    apply: String,
    clear_selector: String,
    destroy_selector: String,
}

pub struct CheckedClick<'a> {
    plan: Witness,
    arm: &'a Arm,
    dispatch: &'a CheckedDispatch,
    apply: &'a CheckedApply,
    source: LiveClickSite,
}

pub fn prepare<'a>(
    witness: &[u8],
    trusted_replay: &[u8],
    files: SourceFiles<'_>,
    dispatch: &'a CheckedDispatch,
    apply: &'a CheckedApply,
    removal: &CheckedIndexedRemoval,
) -> Result<CheckedClick<'a>, String> {
    if witness != trusted_replay {
        return Err(
            "Aeneas Click requires the exact independently replayed original source".into(),
        );
    }
    let plan: Witness = serde_json::from_slice(witness).map_err(|error| error.to_string())?;
    let arm = dispatch
        .arms()
        .iter()
        .find(|arm| arm.tag == plan.tag)
        .ok_or(SOURCE)?;
    if plan.format != "aeneas-live-click-v1"
        || !plan.artifacts.matches(files)
        || plan.root != dispatch.declaration()
        || !apply.matches_source(files)
        || plan.apply != apply.declaration()
        || plan.remove != removal.declaration()
        || plan.clear != removal.clear_declaration()
        || !matches!(&arm.role, Role::Direct { callee, literal: None } if *callee == plan.caller)
    {
        return Err(SOURCE.into());
    }
    let original_change = removal.source_change(aeneas_set_all::SourceFiles {
        lean: files.lean,
        lean_object: files.lean_object,
        llbc: files.llbc,
    })?;
    let root = dispatch.source_id(files)?;
    let file: l::Source = serde_json::from_slice(files.llbc).map_err(|error| error.to_string())?;
    let approved = llbc_host_capabilities::resolve(&file, files.bindings)?;
    let source = check_click_site(&file, root, plan.tag, &approved)?;
    let (namespace, _) = plan.root.split_once('.').ok_or(SOURCE)?;
    let naming = |id| {
        let declared = file
            .translated
            .fun_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl: &&l::Declaration| decl.def_id == id && decl.item_meta.is_local)?;
        qualified_rust_path(
            namespace,
            &file.translated.crate_name,
            &declared.item_meta.name,
        )
    };
    if source.model != original_change.model
        || source.clear_selector != plan.clear_selector
        || source.destroy_selector != plan.destroy_selector
        || [
            (source.caller, &plan.caller),
            (source.matches, &plan.matches),
            (source.target_id, &plan.target_id),
            (source.clear, &plan.clear),
            (source.remove, &plan.remove),
            (source.apply, &plan.apply),
        ]
        .into_iter()
        .any(|(id, expected)| naming(id).as_deref() != Some(expected))
    {
        return Err(SOURCE.into());
    }
    Ok(CheckedClick {
        plan,
        arm,
        dispatch,
        apply,
        source,
    })
}

impl<'a> CheckedClick<'a> {
    /// Enroll Click into the registry shared with the other checked arms.
    /// The original Apply declaration still names the owned mount function.
    pub fn append_with_live_apply(
        &self,
        registry: &mut Registry<'_>,
        apply: &RegistryApply,
        removal: &CheckedIndexedRemoval,
        files: SourceFiles<'_>,
    ) -> Result<BoundArm<'a>, String> {
        if !self.plan.artifacts.matches(files)
            || removal.declaration() != self.plan.remove
            || removal.clear_declaration() != self.plan.clear
            || removal
                .source_change(aeneas_set_all::SourceFiles {
                    lean: files.lean,
                    lean_object: files.lean_object,
                    llbc: files.llbc,
                })?
                .model
                != self.source.model
        {
            return Err(SOURCE.into());
        }
        let layout = self.apply.live_layout(registry)?;
        let target = apply.resolve_registry_target(
            files,
            (layout.app, layout.model, layout.model_field),
            registry,
        )?;
        let functions = registry.program.functions.len();
        let capabilities = registry.capabilities.len();
        let abi = registry.targets.external.clone();
        let result = removal
            .append_to(registry)
            .and_then(|removal| self.append_to(registry, target, removal));
        if result.is_err() {
            registry.program.functions.truncate(functions);
            registry.capabilities.truncate(capabilities);
            registry.targets.external = abi;
        }
        result
    }

    /// Enroll the Click body using ordinary certified Aeneas selectors and
    /// private live operations already enrolled by this compilation.
    pub fn append_to(
        &self,
        registry: &mut Registry<'_>,
        apply: c::FunctionId,
        removal: LinkedRemoval,
    ) -> Result<BoundArm<'a>, String> {
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let (app, event) = self.dispatch.resolve_layouts(&layouts)?;
        let parent = self.apply.live_layout(registry)?;
        if app != parent.app || parent.model_field != self.source.model_field {
            return Err(SOURCE.into());
        }
        let (match_fn, target) = (
            *registry
                .declarations
                .get(&self.plan.matches)
                .ok_or(SOURCE)?,
            *registry
                .declarations
                .get(&self.plan.target_id)
                .ok_or(SOURCE)?,
        );
        let model = c::Type::External(c::ExternalType::Record {
            record: parent.model,
            access: RW,
        });
        let event_ty = c::Type::Record(event);
        for (id, parameters, result) in [
            (match_fn, &[event_ty, c::Type::Str][..], c::Type::Bool),
            (
                target,
                &[event_ty][..],
                c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            ),
            (removal.clear, &[model][..], c::Type::Bool),
            (removal.remove, &[model, U32][..], c::Type::Bool),
            (
                apply,
                &[parent.app_type(), c::Type::Bool][..],
                c::Type::Unit,
            ),
        ] {
            if registry.program.functions.get(id.0).is_none_or(|function| {
                function.parameters != parameters || function.result != result
            }) || registry
                .targets
                .external
                .as_ref()
                .is_some_and(|abi| abi.roots.contains(&id))
            {
                return Err(SOURCE.into());
            }
        }
        let source = &self.source;
        let ids = BTreeMap::from([
            (source.app, app),
            (source.event, event),
            (source.model, parent.model),
        ]);
        let calls = BTreeMap::from([
            (source.matches, match_fn),
            (source.target_id, target),
            (source.clear, removal.clear),
            (source.remove, removal.remove),
            (source.apply, apply),
        ]);
        let function = c::FunctionId(registry.program.functions.len());
        let mut abi = registry.targets.external.clone().ok_or(SOURCE)?;
        let first = registry.capabilities.len();
        let body = source
            .lower(
                &ids,
                &calls,
                &mut Effects {
                    function,
                    capabilities: &mut registry.capabilities,
                    abi: &mut abi,
                },
            )
            .inspect_err(|_| registry.capabilities.truncate(first))?;
        registry.targets.external = Some(abi);
        registry.program.functions.push(body);
        Ok(BoundArm {
            source: self.arm,
            function,
        })
    }
}

#[cfg(test)]
mod tests;
