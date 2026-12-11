//! Preflight the opt-in mount assembly using independently checked storage
//! evidence. The normal hosted Aeneas frontend retains its own admission.
use super::*;
use crate::{
    aeneas_core::{
        LinkedProgram, SourceArtifacts, lower_hosted_program, lower_private_render_program,
        render_replay::{AppendRole, RenderReplay},
        source_profile,
    },
    aeneas_drain::{LayoutTables, SourceFiles},
    aeneas_event_prefix::CheckedDispatch,
    aeneas_restore_prefix::Stamp,
    llbc,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};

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
    first_render: first_render::FirstRender,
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
    let first_render = first_render::FirstRender::from_replay(
        scope.first_render.witness,
        scope.first_render.trusted,
        files,
        &caller.plan.mount,
    )?;
    Ok(CheckedScope {
        caller,
        files,
        document: scope.document.trusted,
        first_render,
    })
}

impl CheckedScope<'_> {
    pub fn root(&self) -> &str {
        &self.caller.plan.mount
    }

    /// Try ordinary hosted lowering without the caller's render authority.
    pub fn preflight_helpers(&self) -> Result<(), String> {
        let document = ScopeDocument::parse(self)?;
        lower_hosted_program(
            &document.bytes,
            &self.helper_roots(),
            &document.llbc,
            self.files.bindings,
        )?;
        Ok(())
    }

    /// Assemble exactly the two checked public roots from the replayed
    /// closure. The independent proof driver supplies the trusted receipt.
    pub fn assemble(
        &self,
        replay: Replay<'_>,
        selected: &[SelectedExport<'_>],
    ) -> Result<(c::CompilationUnit, HostTargets), String> {
        self.assemble_scope(replay, selected, None, |_| {
            Err("no event appendix supplied for mount-only assembly".into())
        })
    }

    /// Compile the three original exports in one checked Core unit. The
    /// borrowed event helpers share the App ABI and its nominal layouts.
    pub fn assemble_application(
        &self,
        replay: Replay<'_>,
        change: &crate::aeneas_change_set_all::CheckedChangeSetAll<'_>,
        event: crate::aeneas_on_event::EventReplays<'_>,
        selected: &[SelectedExport<'_>],
    ) -> Result<(c::CompilationUnit, HostTargets), String> {
        self.assemble_scope(
            replay,
            selected,
            Some(change.checked_dispatch()),
            |registry| crate::aeneas_on_event::append(change, event, self.files, registry),
        )
    }

    pub(crate) fn assemble_scope(
        &self,
        replay: Replay<'_>,
        selected: &[SelectedExport<'_>],
        event: Option<&CheckedDispatch>,
        append_event: impl FnOnce(&mut Registry<'_>) -> Result<c::FunctionId, String>,
    ) -> Result<(c::CompilationUnit, HostTargets), String> {
        let mount = &self.caller.plan.mount;
        let unmount = self.caller.fragments.unmount_declaration();
        let required = [
            Some(mount.as_str()),
            Some(unmount),
            event.map(CheckedDispatch::declaration),
        ];
        if selected.len() != required.iter().flatten().count()
            || !required
                .iter()
                .flatten()
                .all(|name| selected.iter().any(|export| export.declaration == *name))
        {
            return Err("scoped renderer may only be reached by its checked mount closure".into());
        }
        let document = ScopeDocument::parse(self)?;
        let proof = Closure::from_replay(
            replay,
            self.document,
            &document.tree,
            &self.first_render.first_view,
        )?;
        let roots = self.helper_roots();
        let appends = proof
            .appends
            .iter()
            .map(AppendClaim::role)
            .collect::<Vec<_>>();
        let LinkedProgram {
            mut program,
            capabilities,
            targets,
            declarations,
        } = lower_private_render_program(
            &document.bytes,
            &roots,
            &document.llbc,
            self.files.bindings,
            &RenderReplay {
                original: &document.bytes,
                roots: &roots,
                roles: &appends,
            },
        )?;
        let render = *declarations
            .get(&self.first_render.render)
            .ok_or("missing original scoped renderer")?;
        let view = *declarations
            .get(&self.first_render.first_view)
            .ok_or("missing original scoped view")?;
        let mut record_ids = layout_ids(
            &document.tree,
            "records",
            |name| {
                if name.starts_with("_product") {
                    format!("{}.{}", document.module, name)
                } else {
                    name.to_owned()
                }
            },
            c::RecordId,
        )?;
        let enum_ids = layout_ids(&document.tree, "enums", str::to_owned, c::EnumId)?;
        if let Some(dispatch) = event {
            let (nominal, layout) = dispatch.event_layout(self.files)?;
            match record_ids.entry(nominal.to_owned()) {
                Entry::Vacant(entry) => {
                    entry.insert(c::RecordId(program.records.len()));
                    program.records.push(layout);
                }
                Entry::Occupied(entry) if program.records.get(entry.get().0) == Some(&layout) => {}
                Entry::Occupied(_) => {
                    return Err(
                        "combined Aeneas Event layout conflicts with its original nominal".into(),
                    );
                }
            }
            dispatch.resolve_layouts(&LayoutTables {
                record_ids: &record_ids,
                enum_ids: &enum_ids,
                records: &program.records,
                enums: &program.enums,
            })?;
        }
        let mut registry = Registry {
            program,
            capabilities,
            targets,
            declarations,
            profile: document.profile,
            record_ids: &record_ids,
            enum_ids: &enum_ids,
        };
        self.caller.fragments.enroll_drain_host(&mut registry);
        if let Some(dispatch) = event {
            let owned_end = registry.program.functions.len();
            let root = append_event(&mut registry)?;
            if root.0 < owned_end
                || registry.declarations.get(dispatch.declaration()) != Some(&root)
            {
                return Err("scoped assembly needs the original checked event root".into());
            }
            check_event_excludes_owned_append(&registry.program.functions, root, owned_end)?;
        }
        let roles = MountRoles::resolve(&self.caller.plan, &registry)?;
        let storage = c::FunctionId(registry.program.functions.len());
        let mount_slot = selected
            .iter()
            .position(|export| export.declaration == mount)
            .ok_or("scoped render requires its original mount")?;
        let (unit, targets) = self.caller.assemble(registry, selected)?;
        self.first_render.check(
            &unit,
            unit.exports()[mount_slot].function,
            storage,
            &roles,
            Some((render, view)),
        )?;
        Ok((unit, targets))
    }

    fn helper_roots(&self) -> Vec<String> {
        let plan = &self.caller.plan;
        [
            &plan.route,
            &plan.install,
            &plan.apply,
            &plan.required,
            &plan.focus,
        ]
        .into_iter()
        .cloned()
        .collect()
    }
}

fn check_event_excludes_owned_append(
    functions: &[c::Function],
    event: c::FunctionId,
    owned_end: usize,
) -> Result<(), String> {
    let mut pending = vec![event];
    let mut checked = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !checked.insert(id.0) {
            continue;
        }
        let body = functions
            .get(id.0)
            .ok_or("unknown event function in the checked unit")?;
        for instruction in body.blocks.iter().flat_map(|block| &block.instructions) {
            match instruction.operation {
                c::Operation::Call { function, .. } => pending.push(function),
                c::Operation::VectorAppend { .. } if id.0 < owned_end => {
                    return Err("live event cannot reuse a mount-only owned vector bound".into());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

struct ScopeDocument {
    tree: Value,
    bytes: Vec<u8>,
    llbc: llbc::Source,
    module: String,
    profile: c::PointerWidth,
}

impl ScopeDocument {
    fn parse(scope: &CheckedScope<'_>) -> Result<Self, String> {
        let envelope: Value = serde_json::from_slice(scope.document).map_err(|e| e.to_string())?;
        let tree = envelope
            .get("private_aeneas_result")
            .cloned()
            .ok_or("missing exact private mount IR")?;
        if tree["functions"][0]["name"].as_str() != Some(scope.root()) {
            return Err("scoped document has a different original mount root".into());
        }
        let module = tree["source_target"]["module_name"]
            .as_str()
            .ok_or("missing exact mount module")?
            .to_owned();
        let string = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).map_err(|e| e.to_string());
        let source = SourceArtifacts {
            module_name: module.clone(),
            llbc: string(scope.files.llbc)?,
            lean_module: string(scope.files.lean)?,
        };
        let bytes = serde_json::to_vec(&tree).map_err(|e| e.to_string())?;
        let profile = source_profile(&bytes, Some(&source))?;
        let llbc = serde_json::from_slice(scope.files.llbc).map_err(|e| e.to_string())?;
        Ok(Self {
            tree,
            bytes,
            llbc,
            module,
            profile,
        })
    }
}

fn layout_ids<T>(
    tree: &Value,
    key: &str,
    name: impl Fn(&str) -> String,
    id: impl Fn(usize) -> T,
) -> Result<BTreeMap<String, T>, String> {
    tree[key]
        .as_array()
        .ok_or("missing scoped layout inventory")?
        .iter()
        .enumerate()
        .map(|(index, layout)| {
            Ok((
                name(
                    layout["name"]
                        .as_str()
                        .ok_or("missing scoped layout name")?,
                ),
                id(index),
            ))
        })
        .collect()
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct Closure {
    format: String,
    document: Stamp,
    functions: Vec<String>,
    appends: [AppendClaim; 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
struct AppendClaim {
    initializer: String,
    owner: String,
    element: String,
    arity: usize,
}

impl AppendClaim {
    fn role(&self) -> AppendRole<'_> {
        AppendRole {
            initializer: &self.initializer,
            owner: &self.owner,
            element: &self.element,
            arity: self.arity,
        }
    }
}

impl Closure {
    fn from_replay(
        replay: Replay<'_>,
        document: &[u8],
        tree: &Value,
        first_view: &str,
    ) -> Result<Self, String> {
        if replay.witness != replay.trusted {
            return Err(
                "scoped mount requires independently replayed source and byte claims".into(),
            );
        }
        let closure: Self = serde_json::from_slice(replay.trusted).map_err(|e| e.to_string())?;
        let declarations = tree["functions"]
            .as_array()
            .ok_or("missing scoped functional declarations")?;
        if closure.format != "aeneas-scoped-mount-closure-v1"
            || !closure.document.matches(document)
            || !declarations
                .iter()
                .map(|entry| entry["name"].as_str())
                .eq(closure.functions.iter().map(|name| Some(name.as_str())))
            || closure
                .appends
                .iter()
                .filter(|role| role.initializer == first_view)
                .count()
                != 1
            || closure.appends.iter().any(|role| {
                !closure.functions.contains(&role.initializer)
                    || !closure.functions.contains(&role.owner)
            })
        {
            return Err("scoped mount proof coverage differs from its original closure".into());
        }
        Ok(closure)
    }
}
