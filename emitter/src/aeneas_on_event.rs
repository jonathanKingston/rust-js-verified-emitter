//! Assemble the complete unchanged on_event in a caller's checked Aeneas unit.
use crate::{
    aeneas_apply, aeneas_change_apply,
    aeneas_change_set_all::{CheckedChangeSetAll, Replay},
    aeneas_click, aeneas_double_click,
    aeneas_drain::SourceFiles,
    aeneas_finish_keyboard::{self, EditDependencies},
    aeneas_hash_change, aeneas_indexed_removal, aeneas_submit, aeneas_title_edit,
    compilation::aeneas_live::Registry,
};
use core_ir as c;

/// Candidate roles and their independently replayed inputs for the same
/// linked Lean source and original authorized host table.
#[derive(Clone, Copy)]
pub struct EventReplays<'a> {
    pub change_apply: Replay<'a>,
    pub change_helpers: Replay<'a>,
    pub apply: Replay<'a>,
    pub submit: Replay<'a>,
    pub submit_hosts: Replay<'a>,
    pub click: Replay<'a>,
    pub removal: Replay<'a>,
    pub double_click: Replay<'a>,
    pub double_click_body: Replay<'a>,
    pub finish_keyboard: Replay<'a>,
    pub keydown_hosts: Replay<'a>,
    pub title_edit: Replay<'a>,
    pub hash_change: Replay<'a>,
}

/// Enroll all original arms and the single public dispatcher. The caller
/// supplies the checked ordinary dependencies and selects the final exports.
/// A refused arm withdraws every entry added by this call.
pub fn append(
    change: &CheckedChangeSetAll<'_>,
    replay: EventReplays<'_>,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<c::FunctionId, String> {
    let dispatch = change.checked_dispatch();
    if registry.declarations.contains_key(dispatch.declaration()) {
        return Err("Aeneas event root is already enrolled in the caller".into());
    }
    let apply = aeneas_apply::prepare(replay.apply.witness, replay.apply.trusted, files)?;
    let removal = aeneas_indexed_removal::prepare(
        replay.removal.witness,
        replay.removal.trusted,
        crate::aeneas_set_all::SourceFiles {
            lean: files.lean,
            lean_object: files.lean_object,
            llbc: files.llbc,
        },
    )?;
    let click = aeneas_click::prepare(
        replay.click.witness,
        replay.click.trusted,
        files,
        dispatch,
        &apply,
        &removal,
    )?;
    let hash = aeneas_hash_change::prepare(
        replay.hash_change.witness,
        replay.hash_change.trusted,
        files,
        dispatch,
        &apply,
    )?;
    let title = aeneas_title_edit::prepare(
        replay.title_edit.witness,
        replay.title_edit.trusted,
        files,
        &removal,
    )?;
    let functions = registry.program.functions.len();
    let capabilities = registry.capabilities.len();
    let imports = registry.targets.imports.len();
    let abi = registry.targets.external.clone();
    let declarations = registry.declarations.clone();
    let result = (|| {
        let borrowed = aeneas_change_apply::append_registry(
            replay.change_apply,
            replay.apply,
            change,
            files,
            registry,
        )?;
        let change = borrowed.append_change(change, replay.change_helpers, files, registry)?;
        let submit = aeneas_submit::append(
            dispatch,
            replay.submit,
            replay.submit_hosts,
            &borrowed,
            files,
            registry,
        )?;
        let click = click.append_with_live_apply(registry, &borrowed, &removal, files)?;
        let double = aeneas_double_click::append(
            dispatch,
            replay.double_click,
            replay.double_click_body,
            &borrowed,
            files,
            registry,
        )?;
        let [focus, keyboard] = aeneas_finish_keyboard::append(
            dispatch,
            replay.finish_keyboard,
            replay.keydown_hosts,
            EditDependencies {
                title: &title,
                apply: &apply,
                borrowed: &borrowed,
            },
            files,
            registry,
        )?;
        let hash = hash.append_with_live_apply(registry, &borrowed, files)?;
        dispatch.append_to(
            registry,
            &[submit, change.arm, click, double, focus, keyboard, hash],
        )
    })();
    if result.is_err() {
        registry.program.functions.truncate(functions);
        registry.capabilities.truncate(capabilities);
        registry.targets.imports.truncate(imports);
        registry.targets.external = abi;
        registry.declarations = declarations;
    }
    result
}
