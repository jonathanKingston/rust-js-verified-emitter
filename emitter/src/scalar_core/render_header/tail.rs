//! Source inventory for the detached render traversal after the DOM header.
//! The row and final-cursor consumers still require independent lowering.
use super::*;
use crate::scalar_core::{optional_records, vectors::private_observation};
use serde_json::json;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Tail {
    pub(crate) row: l::Id,
    pub(crate) id_field: usize,
    pub(crate) reconcile: Site,
    pub(crate) finish: Site,
    pub(crate) editing_match: l::Id,
    pub(crate) editing_payload: l::Id,
    pub(crate) advance: l::Id,
}

pub(crate) fn check<'s>(
    source: &'s l::Source,
    declaration: &'s l::Declaration,
    view: &LiveView<'s>,
    header: &Header<'s>,
    records: &RecordContext<'s>,
) -> Result<Tail> {
    let frame = Frame::new(declaration, 2, 2)?;
    let mut matching =
        frame.root.iter().enumerate().filter(|(_, row)| {
            row["id"] == header.row_loop_site && row["kind"].get("Loop").is_some()
        });
    let (position, original) = matching.next().ok_or(SHAPE)?;
    require(matching.next().is_none())?;

    let roles = view.roles();
    let traversal = private_observation::Witness::certify(
        source,
        declaration,
        records,
        private_observation::OwnedField {
            traversal: position,
            owner: header.page_local,
            field: 0,
        },
        |callee| callee.argument == 1 && callee.element == roles.task,
    )?;
    require(traversal.owner_type == roles.output_type)?;
    let loop_rows = rows(&original["kind"]["Loop"])?;
    let mut observations = Steps::new(&loop_rows[traversal.element_view.position + 1..]);
    let mention = observations.next()?;
    let editing_view = &frame.ty(2)?["Untagged"]["Ref"][1];
    let editing = project(&frame.place(2)?, json!("Deref"), editing_view);
    require(mention["kind"] == json!({"PlaceMention":editing}))?;
    let editing_match = observations.next()?;
    let switch = &editing_match["kind"]["Switch"];
    require(switch["data"]["scrutinee"] == json!({"Discriminant":editing}))?;
    let typed = serde_json::from_value::<l::Statement>(editing_match.clone()).map_err(|_| SHAPE)?;
    let l::StatementKind::Switch(typed) = typed.kind else {
        return Err(SHAPE.into());
    };
    let option: l::Untagged<l::Type> =
        serde_json::from_value(editing_view.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(option) = option.get() else {
        return Err(SHAPE.into());
    };
    let (none, some) = optional_records::optional_arms(&typed, option)?;
    let branch = |index: usize| rows(&switch["branches"][index]);
    let mut absent = Steps::new(branch(none)?);
    let not_editing = frame.use_(absent.next()?, bool_value(false), &bool_ty())?;
    absent.done()?;
    let mut present = Steps::new(branch(some)?);
    let copy = readonly_host_leaf::copy_u32(source)?;
    let payload = present.next()?;
    let option_field = project(&editing, json!({"Field":[1,0]}), &u32_ty());
    let observed = frame.copy(payload, &option_field, &copy)?;
    let value = frame.copy(present.next()?, observed, &copy)?;
    let task = frame.place(traversal.element_values[1])?;
    let task = project(&task, json!("Deref"), &task["ty"]["Untagged"]["Ref"][1]);
    let id_field = roles.clone.fields[0].field;
    let id_value = frame.copy(present.next()?, &field(&task, id_field, &u32_ty()), &copy)?;
    require(frame.eq(present.next()?, value, move_(id_value))? == not_editing)?;
    present.done()?;

    let list = frame.place(header.list_local)?;
    let list_ref = frame.unit_loan(observations.next()?, &list)?;
    let list_forward = project(list_ref, json!("Deref"), &list["ty"]);
    let list_argument = frame.unit_loan(observations.next()?, &list_forward)?;
    let task_argument = frame.unit_loan(observations.next()?, &task)?;
    let active = frame.copy(
        observations.next()?,
        not_editing,
        &readonly_host_leaf::copy_bool(source)?,
    )?;
    let candidate = frame.place(header.child_local)?;
    let prior = frame.use_(observations.next()?, move_(&candidate), &candidate["ty"])?;
    let step = frame.call(
        observations.next()?,
        &[
            move_(list_argument),
            move_(task_argument),
            move_(active),
            move_(prior),
        ],
        2,
    )?;
    require(
        step.target == traversal.consumer.callee
            && step.site == traversal.consumer.call.statement_id
            && step.out["ty"] == candidate["ty"],
    )?;
    require(frame.use_(observations.next()?, move_(step.out), &candidate["ty"])? == &candidate)?;
    let cursor = frame.place(header.cursor_local)?;
    let increment = observations.next()?;
    let (new_cursor, expression) = frame.assign(increment)?;
    require(
        new_cursor["ty"] == u32_ty()
            && *expression
                == json!({
                    "BinaryOp":[{"Add":"Panic"},{"Copy":[cursor,copy]},u32_value(1)]
                }),
    )?;
    require(
        frame.use_(observations.next()?, move_(new_cursor), &u32_ty())? == &cursor
            && observations.next()?["kind"] == json!({"Continue":0}),
    )?;
    observations.done()?;

    let mut final_steps = Steps::new(&frame.root[position + 1..]);
    let rest = frame.use_(final_steps.next()?, move_(&candidate), &candidate["ty"])?;
    let finish = frame.call(final_steps.next()?, &[move_(rest)], 0)?;
    let original_finish = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|callee| callee.def_id == finish.target)
        .ok_or(SHAPE)?;
    Frame::new(original_finish, 1, 0)?;
    require(
        original_finish.signature["inputs"] == json!([candidate["ty"]])
            && original_finish.signature["output"] == *frame.ty(0)?
            && finish.out["ty"] == *frame.ty(0)?,
    )?;

    let page = frame.place(header.page_local)?;
    let view_site = frame
        .root
        .iter()
        .find(|row| row["id"] == header.view.statement)
        .ok_or(SHAPE)?;
    let [first, ..] = rows(&view_site["kind"]["Call"]["on_unwind"])? else {
        return Err(SHAPE.into());
    };
    let scratch = id(&first["kind"]["StorageDead"])?;
    let releases =
        Releases::identify_records(source, records, &BTreeSet::from([roles.output_type]));
    let panic_id = l::generated_destruct::panic_in_cleanup(source)?.ok_or(SHAPE)?;
    let cleanup = HeaderCleanup {
        frame: &frame,
        page: &page,
        releases,
        cleanup_slots: [scratch, 2, 1],
        panic_id,
    };
    cleanup.edge(&finish)?;
    let (result, unit) = frame.assign(final_steps.next()?)?;
    require(
        local(result)? == 0
            && *unit
                == json!({"Aggregate":[{"Adt":[frame.ty(0)?["Untagged"]["Adt"],null,null]},[]]}),
    )?;
    let drop = &final_steps.next()?["kind"]["Drop"];
    let owned: l::Untagged<l::Type> =
        serde_json::from_value(page["ty"].clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(owned) = owned.get() else {
        return Err(SHAPE.into());
    };
    require(
        drop["place"] == page
            && cleanup
                .releases
                .accepts(owned, &drop["fn_ptr"], &drop["kind"], frame.bound)?,
    )?;
    frame.end_storage(&drop["on_unwind"], &[scratch, 2, 1], &json!("UnwindResume"))?;
    require(final_steps.next()?["kind"] == "Return")?;
    final_steps.done()?;
    Ok(Tail {
        row: roles.task,
        id_field,
        reconcile: Site::from(&step),
        finish: Site::from(&finish),
        editing_match: id(&editing_match["id"])?,
        editing_payload: id(&payload["id"])?,
        advance: id(&increment["id"])?,
    })
}
