//! Authenticate the private Set All role at the original live Change call.
use crate::{
    aeneas_core::{qualified_rust_declaration, qualified_rust_path},
    aeneas_drain::{LayoutTables, SourceFiles},
    aeneas_event_prefix::{Arm, CheckedDispatch, Role},
    aeneas_restore_prefix::Artifacts,
    aeneas_set_all::CheckedSetAll,
    compilation::{
        HostTargets,
        aeneas_live::{Registry, resolve_ordinary_host},
    },
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    llbc_unit::{ChangeSetAllSite, check_change_set_all_site},
};
use core_ir as c;
use serde::Deserialize;

pub(crate) mod helpers;

const SOURCE: &str = "Aeneas Change Set All differs from the original source call site";
const LIVE_APPLY: &str =
    "Aeneas Change Set All requires checked live Apply over a read-only App in the caller registry";
const U32: c::Type = c::Type::UInt(c::UInt::U32);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    role: Plan,
    artifacts: Artifacts,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    format: String,
    root: String,
    tag: u32,
    caller: String,
    closest: String,
    selector: Vec<u8>,
    checked: String,
    mutation: String,
    apply: String,
}

#[derive(Clone, Copy)]
pub struct Replay<'a> {
    pub witness: &'a [u8],
    /// Independently regenerated from the original Lean source and host table.
    pub trusted: &'a [u8],
}

pub struct CheckedChangeSetAll<'a> {
    dispatch: &'a CheckedDispatch,
    arm: &'a Arm,
    mutation: &'a CheckedSetAll,
    site: ChangeSetAllSite,
    artifacts: Artifacts,
    model: String,
    apply: String,
    closest: CheckedHost,
    checked: CheckedHost,
    helper_declarations: [String; 7],
    helper_records: [String; 2],
}

struct CheckedHost {
    module: String,
    export: String,
    signature: c::HostCapability,
}

impl CheckedHost {
    fn new(host: ResolvedCapability, parameters: Vec<c::Type>, result: c::Type) -> Self {
        Self {
            module: host.target_module,
            export: host.target_export,
            signature: c::HostCapability {
                name: host.symbol,
                parameters,
                result,
            },
        }
    }

    fn matches(
        &self,
        mapping: &crate::compilation::HostMapping,
        signature: &c::HostCapability,
    ) -> bool {
        mapping.specifier == self.module
            && mapping.exported_name == self.export
            && signature == &self.signature
    }

    fn resolve(
        &self,
        targets: &HostTargets,
        capabilities: &[c::HostCapability],
        abi: &c::ExternalAbi,
    ) -> Result<(), String> {
        resolve_ordinary_host(
            targets,
            capabilities,
            abi,
            (&self.module, &self.export),
            &self.signature,
        )
        .map(|_| ())
        .map_err(|error| format!("{}: {error}", self.signature.name))
    }
}

/// Bind an independently replayed Change role to the dispatch and indexed
/// mutation proofs for the same extraction. Rust supplies the live loan and
/// failure ordering; Aeneas supplies the exact source call identities.
pub fn prepare<'a>(
    replay: Replay<'_>,
    dispatch: &'a CheckedDispatch,
    mutation: &'a CheckedSetAll,
    files: SourceFiles<'_>,
) -> Result<CheckedChangeSetAll<'a>, String> {
    if replay.witness != replay.trusted {
        return Err("Aeneas Change Set All requires the exact trusted replay".into());
    }
    let witness: Witness = serde_json::from_slice(replay.witness).map_err(|err| err.to_string())?;
    let plan = witness.role;
    if plan.format != "aeneas-change-set-all-v1" || !witness.artifacts.matches(files) {
        return Err("Aeneas Change Set All source artifacts or bindings differ".into());
    }
    let arm = dispatch
        .arms()
        .iter()
        .find(|arm| arm.tag == plan.tag)
        .ok_or(SOURCE)?;
    if plan.root != dispatch.declaration()
        || plan.mutation != mutation.declaration()
        || !matches!(&arm.role, Role::Direct { callee, literal: None } if *callee == plan.caller)
    {
        return Err(SOURCE.into());
    }
    let root = dispatch.source_id(files)?;
    let selected_mutation = mutation.source_id(files)?;
    let source: l::Source = serde_json::from_slice(files.llbc).map_err(|err| err.to_string())?;
    let approved = llbc_host_capabilities::resolve(&source, files.bindings)?;
    let site = check_change_set_all_site(&source, root, plan.tag, &approved)?;
    let (owner, _) = plan.root.split_once('.').ok_or(SOURCE)?;
    let qualify =
        |path: &[l::PathPart]| qualified_rust_path(owner, &source.translated.crate_name, path);
    let declaration = |id: l::Id| {
        let decl = source.translated.fun_decls.get(id)?.as_ref()?;
        (decl.def_id == id).then_some(decl)
    };
    let matching_name = |id, name: &str| {
        declaration(id)
            .and_then(|decl| qualify(&decl.item_meta.name))
            .as_deref()
            == Some(name)
    };
    if site.mutation != selected_mutation
        || !matching_name(site.caller, &plan.caller)
        || !matching_name(site.apply, &plan.apply)
        || !matching_name(site.checked_host, &plan.checked)
        || qualified_rust_declaration(owner, &source, site.closest).as_deref()
            != Some(&plan.closest)
        || site.selector.as_bytes() != plan.selector
    {
        return Err(SOURCE.into());
    }
    let model_decl = source
        .translated
        .type_decls
        .get(site.model)
        .and_then(Option::as_ref)
        .filter(|decl| decl.def_id == site.model)
        .ok_or(SOURCE)?;
    let model = qualify(&model_decl.item_meta.name).ok_or(SOURCE)?;
    let [matches, target, checked, event, closest, id, optional] = site
        .helpers
        .map(|id| qualified_rust_declaration(owner, &source, id).ok_or(SOURCE));
    let helper_declarations = [
        matches?, target?, checked?, event?, closest?, id?, optional?,
    ];
    let [event, element] = [site.event, site.element].map(|id| {
        source
            .translated
            .type_decls
            .get(id)
            .and_then(Option::as_ref)
            .filter(|decl| decl.def_id == id)
            .and_then(|decl| qualify(&decl.item_meta.name))
            .ok_or(SOURCE)
    });
    let helper_records = [event?, element?];
    let mut closest = None;
    let mut checked = None;
    for host in approved {
        match host.symbol.as_str() {
            "dom_closest" if host.declaration == site.closest_host => closest = Some(host),
            "dom_checked" if host.declaration == site.checked_host => checked = Some(host),
            _ => {}
        }
    }
    let closest = closest.ok_or(SOURCE)?;
    let checked = checked.ok_or(SOURCE)?;
    Ok(CheckedChangeSetAll {
        dispatch,
        arm,
        mutation,
        site,
        artifacts: witness.artifacts,
        model,
        helper_declarations,
        helper_records,
        apply: plan.apply,
        closest: CheckedHost::new(closest, vec![U32, c::Type::Str], U32),
        checked: CheckedHost::new(checked, vec![U32], c::Type::Bool),
    })
}

impl CheckedChangeSetAll<'_> {
    pub(crate) fn apply_site(
        &self,
        files: SourceFiles<'_>,
    ) -> Result<(&str, &str, &ChangeSetAllSite), String> {
        if !self.artifacts.matches(files) {
            return Err(
                "Aeneas Change and Apply require the same source and host artifacts".into(),
            );
        }
        Ok((self.dispatch.declaration(), &self.apply, &self.site))
    }

    pub(crate) fn selector_declarations(&self) -> [&str; 3] {
        let [matches, target, _, _, closest, ..] = &self.helper_declarations;
        [matches, target, closest]
    }

    pub(crate) fn checked_dispatch(&self) -> &CheckedDispatch {
        self.dispatch
    }

    pub(crate) fn dispatch_source(&self, files: SourceFiles<'_>) -> Result<l::Id, String> {
        self.dispatch.source_id(files)
    }

    pub(crate) fn source_artifacts(&self) -> &Artifacts {
        &self.artifacts
    }

    pub fn arm(&self) -> &Arm {
        self.arm
    }

    pub fn rust_sites(&self) -> (usize, usize, usize) {
        (
            self.site.dispatch,
            self.site.capture,
            self.site.mutation_call,
        )
    }

    pub fn mutation(&self) -> &CheckedSetAll {
        self.mutation
    }

    /// Check the existing registry obligations before a Change adapter can
    /// be enrolled. This makes no new App, renderer, or host registration.
    pub fn check_registry(&self, registry: &Registry<'_>) -> Result<(), String> {
        let apply = registry
            .declarations
            .get(&self.apply)
            .copied()
            .ok_or(LIVE_APPLY)?;
        self.check_registry_at(registry, apply)
    }

    /// Use the private borrowed Apply enrolled for this arm, while leaving
    /// the ordinary mount declaration available to the owned prefix.
    pub(crate) fn check_registry_with_apply(
        &self,
        registry: &Registry<'_>,
        apply: c::FunctionId,
    ) -> Result<(), String> {
        if registry.declarations.values().any(|id| *id == apply) {
            return Err(LIVE_APPLY.into());
        }
        self.check_registry_at(registry, apply)
    }

    fn check_registry_at(
        &self,
        registry: &Registry<'_>,
        apply: c::FunctionId,
    ) -> Result<(), String> {
        if registry.profile != c::PointerWidth::Bits64 {
            return Err("Aeneas Change requires its checked 64-bit registry".into());
        }
        let layouts = LayoutTables {
            record_ids: registry.record_ids,
            enum_ids: registry.enum_ids,
            records: &registry.program.records,
            enums: &registry.program.enums,
        };
        let (app, _) = self.dispatch.resolve_layouts(&layouts)?;
        let model = *registry.record_ids.get(&self.model).ok_or(SOURCE)?;
        if registry.program.records[app.0]
            .fields
            .get(self.site.model_field)
            .is_none_or(|field| field.ty != c::Type::Record(model))
        {
            return Err(SOURCE.into());
        }

        let app_borrow = c::Type::External(c::ExternalType::Record {
            record: app,
            access: c::RecordAccess::ReadOnly,
        });
        let empty = c::ExternalAbi {
            roots: vec![],
            capabilities: vec![],
        };
        let abi = registry.targets.external.as_ref().unwrap_or(&empty);
        if abi.roots.contains(&apply)
            || registry
                .program
                .functions
                .get(apply.0)
                .is_none_or(|callee| {
                    callee.parameters != [app_borrow, c::Type::Bool]
                        || callee.result != c::Type::Unit
                })
        {
            return Err(LIVE_APPLY.into());
        }
        self.closest
            .resolve(&registry.targets, &registry.capabilities, abi)?;
        self.checked
            .resolve(&registry.targets, &registry.capabilities, abi)
    }
}

#[cfg(test)]
mod tests;
