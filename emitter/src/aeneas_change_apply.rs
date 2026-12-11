//! Connect the certified Change continuation to Apply in the unchanged
//! checked live target, keeping the owned mount registry separate.

use crate::{
    aeneas_change_set_all::{CheckedChangeSetAll, Replay},
    aeneas_core::qualified_rust_path,
    aeneas_drain::SourceFiles,
    aeneas_restore_prefix::Artifacts,
    compilation::HostTargets,
    llbc as l, llbc_host_capabilities,
    llbc_unit::aeneas_change_apply::bind_original,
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
    let authorized = llbc_host_capabilities::resolve(&source, files.bindings)?;
    let (unit, targets, apply) =
        bind_original(&source, &authorized, change, namespace, apply, site)?;
    Ok(CheckedChangeApply {
        unit,
        targets,
        apply,
    })
}

#[cfg(test)]
mod tests;
