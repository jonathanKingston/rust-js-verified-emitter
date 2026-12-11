//! Connect the certified Change continuation to Apply in the unchanged
//! checked live target, keeping the owned mount registry separate.

use crate::{
    aeneas_apply,
    aeneas_change_set_all::{CheckedChangeSetAll, Replay, helpers},
    aeneas_core::qualified_rust_path,
    aeneas_drain::SourceFiles,
    aeneas_event_prefix::BoundArm,
    aeneas_restore_prefix::Artifacts,
    compilation::{HostTargets, aeneas_live::Registry},
    llbc as l, llbc_host_capabilities,
    llbc_unit::aeneas_change_apply::{ApplyLayout, bind_original, check_apply},
};
use core_ir as c;
use serde::Deserialize;

const SOURCE: &str = "Aeneas Change Apply differs from its checked original source role";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    role: Role,
    artifacts: Artifacts,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Role {
    format: String,
    root: String,
    tag: u32,
    change: String,
    apply: String,
    app: String,
    model_field: usize,
    editing_field: usize,
    snapshot: String,
    write: String,
    render: String,
    key: String,
}

pub struct CheckedChangeApply {
    unit: c::CompilationUnit,
    targets: HostTargets,
    apply: c::FunctionId,
}

impl CheckedChangeApply {
    pub fn apply(&self) -> c::FunctionId {
        self.apply
    }

    pub fn unit(&self) -> &c::CompilationUnit {
        &self.unit
    }

    pub fn targets(&self) -> &HostTargets {
        &self.targets
    }
}

/// Link the authenticated Aeneas occurrence to the original checked LLBC
/// target, where the live Apply already exists. This preserves that target's
/// exports and does not turn an owned mount helper into a live callee.
pub fn bind(
    replay: Replay<'_>,
    change: &CheckedChangeSetAll<'_>,
    files: SourceFiles<'_>,
) -> Result<CheckedChangeApply, String> {
    let (_, source, namespace, site) = check_site(replay, change, files)?;
    let (_, apply, _) = change.apply_site(files)?;
    let authorized = llbc_host_capabilities::resolve(&source, files.bindings)?;
    let (unit, targets, apply) =
        bind_original(&source, &authorized, change, namespace, apply, site)?;
    Ok(CheckedChangeApply {
        unit,
        targets,
        apply,
    })
}

#[derive(Deserialize)]
struct ApplyIdentity<'a> {
    apply: &'a str,
    snapshot: &'a str,
    render: &'a str,
    app: &'a str,
    write: &'a str,
    key: &'a str,
}

pub struct RegistryApply {
    function: c::FunctionId,
    save: c::FunctionId,
    render: c::FunctionId,
    source_sites: (usize, usize, usize),
    artifacts: Artifacts,
    layout: ApplyLayout,
}

pub struct LinkedChange<'a> {
    pub arm: BoundArm<'a>,
    pub event_constructor: c::FunctionId,
}

impl RegistryApply {
    /// Enroll both original Change branches using the authenticated ordinary
    /// Aeneas helpers and the existing live schedule and mutation lowerings.
    pub fn append_change<'a>(
        &self,
        change: &'a CheckedChangeSetAll<'_>,
        replay: Replay<'_>,
        files: SourceFiles<'_>,
        registry: &mut Registry<'_>,
    ) -> Result<LinkedChange<'a>, String> {
        let selectors = ["TodoMvcModel.matches", "TodoMvcModel.target_id"];
        if selectors
            .iter()
            .any(|name| registry.declarations.contains_key(*name))
        {
            return Err("Aeneas Change selector declaration is already enrolled".into());
        }
        let functions = registry.program.functions.len();
        let caps = registry.capabilities.len();
        let imports = registry.targets.imports.len();
        let abi = registry.targets.external.clone();
        let result = (|| {
            let helpers = helpers::append(change, replay, files, registry)?;
            let apply = self.resolve_change_target(change, registry)?;
            let selector_ids = [helpers.matches, helpers.target];
            let event_constructor = helpers.event;
            let function =
                crate::llbc_unit::append_change(change, files, helpers, apply, registry)?;
            registry
                .declarations
                .extend(selectors.into_iter().map(str::to_owned).zip(selector_ids));
            Ok(LinkedChange {
                arm: BoundArm {
                    source: change.arm(),
                    function,
                },
                event_constructor,
            })
        })();
        if result.is_err() {
            registry.program.functions.truncate(functions);
            registry.capabilities.truncate(caps);
            registry.targets.imports.truncate(imports);
            registry.targets.external = abi;
        }
        result
    }

    /// Resolve this exact private role before adapting the Change schedule.
    pub fn resolve_change_target(
        &self,
        change: &CheckedChangeSetAll<'_>,
        registry: &Registry<'_>,
    ) -> Result<c::FunctionId, String> {
        if self.source_sites != change.rust_sites() || &self.artifacts != change.source_artifacts()
        {
            return Err(SOURCE.into());
        }
        let function = self.checked_function(registry)?;
        change.check_registry_with_apply(registry, function)?;
        Ok(function)
    }

    pub(crate) fn resolve_registry_target(
        &self,
        files: SourceFiles<'_>,
        (app, model, model_field): (c::RecordId, c::RecordId, usize),
        registry: &Registry<'_>,
    ) -> Result<c::FunctionId, String> {
        if !self.artifacts.matches(files)
            || (self.layout.app, self.layout.model, self.layout.model_field)
                != (app, model, model_field)
        {
            return Err(
                "Aeneas event needs the original borrowed Apply for its App and Model".into(),
            );
        }
        self.checked_function(registry)
    }

    fn checked_function(&self, registry: &Registry<'_>) -> Result<c::FunctionId, String> {
        if registry
            .declarations
            .values()
            .any(|id| *id == self.function)
        {
            return Err(SOURCE.into());
        }
        let abi = registry.targets.external.as_ref().ok_or(SOURCE)?;
        check_apply(self.layout, &registry.program.functions, self.function, abi)?;
        let body = registry
            .program
            .functions
            .get(self.function.0)
            .ok_or(SOURCE)?;
        let [_, save, render] = body.blocks.as_slice() else {
            return Err(SOURCE.into());
        };
        for (block, callee) in [(save, self.save), (render, self.render)] {
            if !matches!(block.instructions.last(), Some(c::Instruction {
                operation: c::Operation::Call { function, .. }, ..
            }) if *function == callee)
            {
                return Err(SOURCE.into());
            }
        }
        Ok(self.function)
    }
}

/// Enroll the checked borrowed continuation for the original Change site.
/// The owned mount declaration remains the normal lookup for mount callers.
/// The returned role supplies the private FunctionId to the Change assembler.
pub fn append_registry(
    change_replay: Replay<'_>,
    apply_replay: Replay<'_>,
    change: &CheckedChangeSetAll<'_>,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<RegistryApply, String> {
    let (site, _, _, _) = check_site(change_replay, change, files)?;
    let identity: ApplyIdentity<'_> =
        serde_json::from_slice(apply_replay.witness).map_err(|error| error.to_string())?;
    if identity.apply != site.apply
        || identity.snapshot != site.snapshot
        || identity.render != site.render
        || identity.app != site.app
        || identity.write != site.write
        || identity.key != site.key
    {
        return Err(SOURCE.into());
    }
    let apply = aeneas_apply::prepare(apply_replay.witness, apply_replay.trusted, files)?;
    let app = *registry.record_ids.get(identity.app).ok_or(SOURCE)?;
    let model = match registry
        .program
        .records
        .get(app.0)
        .and_then(|layout| layout.fields.get(site.model_field))
        .map(|field| field.ty)
    {
        Some(c::Type::Record(model)) => model,
        _ => return Err(SOURCE.into()),
    };
    if let Some(id) = registry.declarations.get(identity.apply) {
        if registry
            .targets
            .external
            .as_ref()
            .is_some_and(|abi| abi.roots.contains(id))
            || registry.program.functions.get(id.0).is_none_or(|body| {
                body.parameters != [c::Type::Record(app), c::Type::Bool]
                    || body.result != c::Type::Unit
            })
        {
            return Err("Aeneas mount Apply requires its own original owned declaration".into());
        }
    }
    let functions = registry.program.functions.len();
    let capabilities = registry.capabilities.len();
    let external = registry.targets.external.clone();
    let appended = (|| {
        let render = apply.append_renderer_to(registry, files)?;
        let save = apply.append_save_to(registry)?;
        let function = apply.append_to(registry, save, render)?;
        Ok(RegistryApply {
            function,
            save,
            render,
            source_sites: change.rust_sites(),
            artifacts: change.source_artifacts().clone(),
            layout: ApplyLayout {
                app,
                model,
                model_field: site.model_field,
                editing_field: site.editing_field,
            },
        })
    })();
    if appended.is_err() {
        registry.program.functions.truncate(functions);
        registry.capabilities.truncate(capabilities);
        registry.targets.external = external;
    }
    appended
}

fn check_site<'a>(
    replay: Replay<'_>,
    change: &'a CheckedChangeSetAll<'_>,
    files: SourceFiles<'_>,
) -> Result<
    (
        Role,
        l::Source,
        &'a str,
        &'a crate::llbc_unit::ChangeSetAllSite,
    ),
    String,
> {
    if replay.witness != replay.trusted {
        return Err("Aeneas Change Apply requires the exact trusted replay".into());
    }
    let witness: Witness = serde_json::from_slice(replay.witness).map_err(|err| err.to_string())?;
    let role = witness.role;
    let (root, apply, site) = change.apply_site(files)?;
    if role.format != "aeneas-live-change-apply-v1"
        || !witness.artifacts.matches(files)
        || role.root != root
        || role.apply != apply
        || role.tag != change.arm().tag
        || role.model_field != site.model_field
        || role.editing_field != site.editing_field
        || role.key != site.key
    {
        return Err(SOURCE.into());
    }

    let source: l::Source = serde_json::from_slice(files.llbc).map_err(|err| err.to_string())?;
    let (namespace, _) = root.split_once('.').ok_or(SOURCE)?;
    let qualify =
        |path: &[l::PathPart]| qualified_rust_path(namespace, &source.translated.crate_name, path);
    let original_name = |id: l::Id| {
        let decl = source.translated.fun_decls.get(id)?.as_ref()?;
        (decl.def_id == id).then_some(qualify(&decl.item_meta.name)?)
    };
    let app = source
        .translated
        .type_decls
        .get(site.app)
        .and_then(Option::as_ref)
        .filter(|decl| decl.def_id == site.app)
        .ok_or(SOURCE)?;
    if qualify(&app.item_meta.name).as_deref() != Some(&role.app) {
        return Err(SOURCE.into());
    }
    for (id, expected) in [
        (site.caller, &role.change),
        (site.apply, &role.apply),
        (site.snapshot, &role.snapshot),
        (site.write, &role.write),
        (site.render, &role.render),
    ] {
        if original_name(id).as_deref() != Some(expected) {
            return Err(SOURCE.into());
        }
    }
    Ok((role, source, namespace, site))
}

#[cfg(test)]
mod tests;
