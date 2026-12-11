//! A positive selector observation, then the original optional id write and
//! readonly consumer. A false selector edge performs no calls or stores.
use super::*;

/// Dependencies are the caller's previously checked private bodies.
pub(crate) struct Authority<'a> {
    pub(crate) handler: &'a l::Declaration,
    pub(crate) matches: &'a l::Declaration,
    pub(crate) target_id: &'a l::Declaration,
    pub(crate) apply: &'a l::Declaration,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) selector: &'a str,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) handler: l::Id,
    pub(crate) selector: String,
    pub(crate) matches: l::Id,
    pub(crate) target_id: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) matches_site: u64,
    pub(crate) selected: u64,
    pub(crate) id_site: u64,
    pub(crate) write: u64,
    pub(crate) apply_site: u64,
}

pub(crate) fn check(
    source: &l::Source,
    records: &RecordContext<'_>,
    auth: Authority<'_>,
) -> Result<Witness> {
    if [
        auth.handler.def_id,
        auth.matches.def_id,
        auth.target_id.def_id,
        auth.apply.def_id,
    ]
    .into_iter()
    .collect::<BTreeSet<_>>()
    .len()
        != 4
    {
        return Err(SOURCE.into());
    }
    let scope = Scope::new(source, auth.handler, 2)?;
    let app_ref = local_type(scope.slots, 1)?;
    let event_ref = local_type(scope.slots, 2)?;
    let app = reference(app_ref, "Mut", scope.bound)?;
    let event = reference(event_ref, "Shared", scope.bound)?;
    let optional = optional_u32(source)?;
    if record(source, app)?.def_id != auth.app
        || record(source, event)?.def_id != auth.event
        || auth.app == auth.event
        || record_field(source, app, auth.editing_field)? != optional
    {
        return Err(SOURCE.into());
    }
    closed(
        source,
        auth.handler,
        2,
        &[formal(0, app, "Mut"), formal(1, event, "Shared")],
        scope.unit,
    )?;
    closed(
        source,
        auth.target_id,
        1,
        &[formal(0, event, "Shared")],
        &optional,
    )?;
    closed(
        source,
        auth.apply,
        1,
        &[formal(0, app, "Shared"), boolean()],
        scope.unit,
    )?;
    let event_place = dereference(2, event_ref, event);
    let app_place = dereference(1, app_ref, app);

    let [
        output_live,
        match_live,
        event_live,
        loan,
        selector_live,
        promoted_live,
        promoted,
        selector,
        matches,
        selected,
        promoted_dead,
        selector_dead,
        event_dead,
        id_live,
        id_loan_live,
        id_loan,
        get_id,
        id_loan_dead,
        write,
        id_dead,
        apply_live,
        apply_loan_live,
        apply_loan,
        apply,
        apply_loan_dead,
        apply_dead,
        result,
        tail @ ..,
    ] = rows(scope.body)?
    else {
        return Err(SOURCE.into());
    };
    let match_event = scope.shared(loan, &event_place, event)?;
    let (selector_global, selector_view, str_type) =
        scope.literal(records, promoted, selector, auth.selector)?;
    closed(
        source,
        auth.matches,
        2,
        &[formal(0, event, "Shared"), formal(1, str_type, "Shared")],
        &boolean(),
    )?;
    let condition = scope.call(
        matches,
        auth.matches.def_id,
        2,
        &[moved(match_event), moved(selector_view)],
        &boolean(),
        &[2, 1],
    )?;
    let (yes, no) = bool_arms(selected, condition)?;
    if !rows(yes)?.is_empty() {
        return Err(SOURCE.into());
    }
    let id_event = scope.shared(id_loan, &event_place, event)?;
    let id = scope.call(
        get_id,
        auth.target_id.def_id,
        1,
        &[moved(id_event)],
        &optional,
        &[2, 1],
    )?;
    let field = json!({"kind":{"Projection":[app_place,{"Field":[null,auth.editing_field]}]},"ty":optional});
    if write["kind"] != json!({"Assign":[field,{"Use":[moved(id),"Yes"]}]}) {
        return Err(SOURCE.into());
    }
    let apply_app = scope.shared(apply_loan, &app_place, app)?;
    let finish = scope.call(
        apply,
        auth.apply.def_id,
        1,
        &[moved(apply_app), json!({"Const":bool_constant(false)})],
        scope.unit,
        &[2, 1],
    )?;
    let temps = [
        (condition, match_live, None),
        (match_event, event_live, Some(event_dead)),
        (selector_global, promoted_live, Some(promoted_dead)),
        (selector_view, selector_live, Some(selector_dead)),
        (id, id_live, Some(id_dead)),
        (id_event, id_loan_live, Some(id_loan_dead)),
        (finish, apply_live, Some(apply_dead)),
        (apply_app, apply_loan_live, Some(apply_loan_dead)),
    ];
    scope.distinct(2, &temps.map(|(place, _, _)| place))?;
    marker(output_live, "StorageLive", 0)?;
    for (place, start, end) in temps {
        let local = check_local(scope.slots, place)?;
        marker(start, "StorageLive", local)?;
        if let Some(end) = end {
            marker(end, "StorageDead", local)?;
        }
    }
    let [global_end, selector_end, event_end, return_no, no_tail @ ..] = rows(no)? else {
        return Err(CLEANUP.into());
    };
    for (early, late) in [
        (global_end, promoted_dead),
        (selector_end, selector_dead),
        (event_end, event_dead),
    ] {
        if early["kind"] != late["kind"] {
            return Err(CLEANUP.into());
        }
    }
    scope.return_unit(return_no)?;
    scope.return_unit(result)?;
    let condition_id = check_local(scope.slots, condition)?;
    endings(no_tail, &[condition_id, 2, 1], "Return")?;
    endings(tail, &[condition_id, 2, 1], "Return")?;
    Ok(Witness {
        handler: auth.handler.def_id,
        selector: auth.selector.into(),
        matches: auth.matches.def_id,
        target_id: auth.target_id.def_id,
        apply: auth.apply.def_id,
        editing_field: auth.editing_field,
        matches_site: scope.site(matches)?,
        selected: scope.site(selected)?,
        id_site: scope.site(get_id)?,
        write: scope.site(write)?,
        apply_site: scope.site(apply)?,
    })
}

#[cfg(test)]
mod tests;
