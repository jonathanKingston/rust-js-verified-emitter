//! Preflight the opt-in mount assembly using independently checked storage
//! evidence. The normal hosted Aeneas frontend retains its own admission.
use super::*;
use crate::{
    aeneas_core::{SourceArtifacts, lower_hosted_program, source_profile},
    aeneas_drain::SourceFiles,
    aeneas_restore_prefix::Stamp,
    llbc,
};
use serde_json::Value;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    /// The checked whole JSON theorem's reference bytes, from the replay driver.
    pub document: Replay<'a>,
    /// The independently regenerated stable-source/live-storage conjunction.
    pub storage_certificate: Replay<'a>,
    /// The checked owned-model premise required by the first render.
    pub first_render: Replay<'a>,
    pub rust: &'a [u8],
    pub checked_host: &'a [u8],
    pub source_provenance: &'a [u8],
    pub stable_proof: &'a [u8],
    pub stable_object: &'a [u8],
    pub effect_locations: &'a [u8],
    pub executed_prefixes: &'a [u8],
    pub cleanup_check: &'a [u8],
    pub oxc_check: &'a [u8],
    pub storage_javascript: &'a [u8],
    pub storage_declarations: &'a [u8],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Certificate {
    format: String,
    original: BTreeMap<String, Stamp>,
    stable_source: StableSource,
    ordered_live_effects: OrderedEffects,
    target: BTreeMap<String, Stamp>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct StableSource {
    theorem: String,
    source_equation: Stamp,
    proof: Stamp,
    checked_object: Stamp,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct OrderedEffects {
    evaluator: BTreeMap<String, Stamp>,
    locations: Stamp,
    executed_prefixes: Stamp,
    cleanup_check: Stamp,
    oxc_check: Stamp,
    forged_location_refused: bool,
}

fn matches(stamps: &BTreeMap<String, Stamp>, files: &[(&str, &[u8])]) -> bool {
    stamps.len() == files.len()
        && files
            .iter()
            .all(|(name, bytes)| stamps.get(*name).is_some_and(|stamp| stamp.matches(bytes)))
}

fn validate(
    scope: &Scope<'_>,
    storage_replay: &[u8],
    files: SourceFiles<'_>,
) -> Result<(), String> {
    if scope.document.witness != scope.document.trusted {
        return Err("scoped mount requires the exact kernel-replayed document".into());
    }
    if scope.storage_certificate.witness != scope.storage_certificate.trusted {
        return Err("scoped mount requires the independently replayed storage conjunction".into());
    }
    let cert: Certificate = serde_json::from_slice(scope.storage_certificate.trusted)
        .map_err(|error| error.to_string())?;
    if cert.format != "aeneas-scoped-mount-restore-conjunction-v1"
        || !matches(
            &cert.original,
            &[
                ("lean", files.lean),
                ("leanObject", files.lean_object),
                ("llbc", files.llbc),
                ("bindings", files.bindings),
                ("rust", scope.rust),
                ("checkedHost", scope.checked_host),
                ("sourceProvenance", scope.source_provenance),
                ("privateMountDocument", scope.document.trusted),
            ],
        )
    {
        return Err("scoped mount sources, host or whole document differ from replay".into());
    }
    let stable = &cert.stable_source;
    if stable.theorem != "AeneasTodoRestoreObservations.stable_mount_restore"
        || !stable.source_equation.matches(storage_replay)
        || !stable.proof.matches(scope.stable_proof)
        || !stable.checked_object.matches(scope.stable_object)
    {
        return Err("scoped mount stable source role or evidence differs from replay".into());
    }
    let live = &cert.ordered_live_effects;
    if !live.forged_location_refused
        || !matches(
            &live.evaluator,
            &[
                ("unit", include_bytes!("../../../crates/core-ir/src/lib.rs")),
                (
                    "wire",
                    include_bytes!("../../../crates/core-ir/src/host.rs"),
                ),
            ],
        )
        || !live.locations.matches(scope.effect_locations)
        || !live.executed_prefixes.matches(scope.executed_prefixes)
        || !live.cleanup_check.matches(scope.cleanup_check)
        || !live.oxc_check.matches(scope.oxc_check)
        || !matches(
            &cert.target,
            &[
                ("javascript", scope.storage_javascript),
                ("declarations", scope.storage_declarations),
            ],
        )
    {
        return Err("scoped mount live effects or emitted storage bytes differ from replay".into());
    }
    Ok(())
}

pub struct CheckedScope<'a> {
    caller: CheckedMountCaller,
    files: SourceFiles<'a>,
    document: &'a [u8],
}

/// Authenticate storage and the exact original whole document, then register
/// the original caller with the existing mount, restore and listener checks.
/// A successful preparation carries no authority to admit the render helpers.
pub fn prepare<'a>(
    scope: Scope<'a>,
    caller: Replay<'a>,
    storage: Replay<'a>,
    listeners: Replay<'a>,
    drain: DrainArtifacts<'a>,
    drain_replay: FunctionalReplay<'a>,
) -> Result<CheckedScope<'a>, String> {
    let files = drain.source;
    validate(&scope, storage.trusted, files)?;
    let caller = super::prepare(caller, storage, listeners, drain, drain_replay)?;
    first_render::FirstRender::from_replay(
        scope.first_render.witness,
        scope.first_render.trusted,
        files,
        &caller.plan.mount,
    )?;
    Ok(CheckedScope {
        caller,
        files,
        document: scope.document.trusted,
    })
}

impl CheckedScope<'_> {
    pub fn root(&self) -> &str {
        &self.caller.plan.mount
    }

    /// Try the ordinary supported helper lowering against the authenticated
    /// source. This preflight never substitutes a private render replay for
    /// registration of the original source/callee claims.
    pub fn preflight_helpers(&self) -> Result<(), String> {
        let envelope: Value = serde_json::from_slice(self.document).map_err(|e| e.to_string())?;
        let private = envelope
            .get("private_aeneas_result")
            .ok_or("missing exact private mount IR")?;
        let plan = &self.caller.plan;
        let declaration = &private["functions"][0]["name"];
        if declaration.as_str() != Some(&plan.mount) {
            return Err("scoped document has a different original mount root".into());
        }
        let module = private["source_target"]["module_name"]
            .as_str()
            .ok_or("missing exact mount module")?;
        let string = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).map_err(|e| e.to_string());
        let source = SourceArtifacts {
            module_name: module.into(),
            llbc: string(self.files.llbc)?,
            lean_module: string(self.files.lean)?,
        };
        let document = serde_json::to_vec(private).map_err(|e| e.to_string())?;
        source_profile(&document, Some(&source))?;
        let llbc: llbc::Source =
            serde_json::from_slice(self.files.llbc).map_err(|e| e.to_string())?;
        let roots = [
            &plan.route,
            &plan.install,
            &plan.apply,
            &plan.required,
            &plan.focus,
        ]
        .into_iter()
        .cloned()
        .collect::<Vec<_>>();
        lower_hosted_program(&document, &roots, &llbc, self.files.bindings)?;
        Ok(())
    }
}
