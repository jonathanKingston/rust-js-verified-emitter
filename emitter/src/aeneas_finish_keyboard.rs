//! Join the original FocusOut and KeyDown arms through their common finish_edit.
use crate::{
    aeneas_apply::CheckedApply,
    aeneas_change_apply::RegistryApply,
    aeneas_change_set_all::Replay,
    aeneas_drain::SourceFiles,
    aeneas_event_prefix::{BoundArm, CheckedDispatch, Role},
    aeneas_restore_prefix::Artifacts,
    aeneas_title_edit::CheckedTitleEdit,
    compilation::aeneas_live::Registry,
};
use serde::Deserialize;

const SOURCE: &str = "Aeneas FocusOut and KeyDown differ from the checked original roles";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    role: FinishRole,
    artifacts: Artifacts,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(crate) struct FinishRole {
    format: String,
    pub(crate) root: String,
    pub(crate) focus_tag: u32,
    pub(crate) key_tag: u32,
    pub(crate) save_on_focus_out: bool,
    pub(crate) finish: String,
    pub(crate) keyboard: String,
    pub(crate) target: String,
    pub(crate) matches: String,
    pub(crate) closest: String,
    pub(crate) edit: String,
    pub(crate) apply: String,
    pub(crate) value_host: String,
    pub(crate) key_host: String,
    pub(crate) compare_host: String,
    pub(crate) prevent_host: String,
    pub(crate) edit_selector: String,
    pub(crate) keys: [String; 2],
}

pub(crate) struct EditDependencies<'a, 'source> {
    pub title: &'a CheckedTitleEdit<'source>,
    pub apply: &'a CheckedApply,
    pub borrowed: &'a RegistryApply,
}

/// The pair consumes the same checked title edit and Apply. Its returned
/// bindings remain private until the complete certified dispatcher is enrolled.
pub(crate) fn append<'a>(
    dispatch: &'a CheckedDispatch,
    witness: Replay<'_>,
    hosts: Replay<'_>,
    edit: EditDependencies<'_, '_>,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<[BoundArm<'a>; 2], String> {
    if witness.witness != witness.trusted
        || hosts.witness != hosts.trusted
        || !edit.apply.matches_source(files)
    {
        return Err(SOURCE.into());
    }
    let witness: Witness =
        serde_json::from_slice(witness.witness).map_err(|error| error.to_string())?;
    let role = witness.role;
    if role.format != "aeneas-live-finish-keyboard-v1"
        || role.root != dispatch.declaration()
        || !witness.artifacts.matches(files)
        || role.edit != edit.title.declaration()
        || role.apply != edit.apply.declaration()
    {
        return Err(SOURCE.into());
    }
    let focus = dispatch
        .arms()
        .iter()
        .find(|arm| arm.tag == role.focus_tag)
        .ok_or(SOURCE)?;
    let keyboard = dispatch
        .arms()
        .iter()
        .find(|arm| arm.tag == role.key_tag)
        .ok_or(SOURCE)?;
    if !matches!(&focus.role, Role::Direct { callee, literal: Some(save) } if *callee == role.finish && *save == role.save_on_focus_out)
        || !matches!(&keyboard.role, Role::Direct { callee, literal: None } if *callee == role.keyboard)
    {
        return Err(SOURCE.into());
    }
    let root = dispatch.source_id(files)?;
    let functions = registry.program.functions.len();
    let capabilities = registry.capabilities.len();
    let imports = registry.targets.imports.len();
    let abi = registry.targets.external.clone();
    let result =
        crate::llbc_unit::append_finish_keyboard(root, &role, hosts.witness, edit, files, registry);
    if result.is_err() {
        registry.program.functions.truncate(functions);
        registry.capabilities.truncate(capabilities);
        registry.targets.imports.truncate(imports);
        registry.targets.external = abi;
    }
    let [focus_id, keyboard_id] = result?;
    Ok([
        BoundArm {
            source: focus,
            function: focus_id,
        },
        BoundArm {
            source: keyboard,
            function: keyboard_id,
        },
    ])
}
