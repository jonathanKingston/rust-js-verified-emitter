//! Allocation-only cleanup and protected local lifetimes for the checked
//! source schedule. The borrowed parent is never a drop owner.
use super::*;
use crate::scalar_core::{RecordContext, optional_drops};

const ORDER: &str = "external append requires the original ordered allocation-only cleanup";

pub(super) struct Normal<'a> {
    pub(super) root: &'a Value,
    pub(super) empty: &'a Value,
    pub(super) nonempty: &'a Value,
    pub(super) full: &'a Value,
    pub(super) mutation: &'a Value,
    /// Original storage, already bound to checked operand uses by the schedule.
    pub(super) locals: [l::Id; 5],
    pub(super) root_rows: [&'a Value; 6],
    pub(super) mutation_rows: [&'a Value; 8],
    pub(super) task: &'a Value,
    pub(super) bound: u64,
}

pub(super) fn check(source: &l::Source, normal: Normal<'_>) -> Result<()> {
    let [sum, task, title, vector, append_result] = normal.locals;
    let [trim, empty, from, branch, deny, root_ret] = normal.root_rows;
    let [
        capture,
        construct,
        release,
        append,
        increment,
        write,
        confirm,
        mutation_ret,
    ] = normal.mutation_rows;
    let tracked = [1, 2, sum, task, title, vector, append_result];
    use Event::{Action, Dead, Live};
    let action = |row: &Value| row["id"].as_u64().map(Action).ok_or(ORDER);
    let root_events = [
        Live(sum),
        action(trim)?,
        action(empty)?,
        action(branch)?,
        action(deny)?,
        Dead(sum),
        Dead(2),
        Dead(1),
        action(root_ret)?,
    ];
    let mutation_events = [
        Live(append_result),
        Live(vector),
        action(capture)?,
        Live(task),
        Live(title),
        action(from)?,
        action(construct)?,
        action(release)?,
        Dead(title),
        action(append)?,
        Dead(task),
        Dead(vector),
        Dead(append_result),
        action(increment)?,
        action(write)?,
        action(confirm)?,
        Dead(sum),
        Dead(2),
        Dead(1),
        action(mutation_ret)?,
    ];
    normal_events(normal.root, &tracked, &root_events)?;
    normal_events(normal.mutation, &tracked, &mutation_events)?;
    for block in [normal.empty, normal.nonempty, normal.full] {
        normal_events(block, &tracked, &[])?;
    }

    // Trim and emptiness have no owned Rust destructor to run. String::from
    // has not initialized the result on its exceptional edge.
    let exits = [sum, 2, 1];
    for row in [trim, empty, from] {
        outgoing(
            &row["kind"]["Call"]["on_unwind"],
            &exits,
            &json!("UnwindResume"),
        )?;
    }

    // The String was moved into the fresh Task before its normal conditional
    // drop. Preserve the original fallback inventory even for that vacant drop.
    let release_drop = &release["kind"]["Drop"];
    let task_ty = parse_type(&normal.task["ty"])?;
    let l::Type::Adt(task_adt) = task_ty.get() else {
        return Err(ORDER.into());
    };
    let records = RecordContext {
        owned_text: Intrinsics::identify(source)?,
        option_drops: optional_drops::Intrinsics::identify(
            source,
            l::option_schema::identify(source)?,
        )?,
        ..RecordContext::default()
    };
    let releases =
        wire_drop::Releases::identify_records(source, &records, &BTreeSet::from([task_adt.id]));
    let panic = l::generated_destruct::panic_in_cleanup(source)?.ok_or(ORDER)?;
    let terminate = json!({"UnwindTerminate":["InCleanup",
        {"id":panic,"generics":arguments(json!([]),json!([]))}]});
    let check_task_release = |unwind: &Value| -> Result<Value> {
        let [release, rest @ ..] = unwind["statements"]
            .as_array()
            .map(Vec::as_slice)
            .ok_or(ORDER)?
        else {
            return Err(ORDER.into());
        };
        let drop = &release["kind"]["Drop"];
        let target = drop["fn_ptr"]["kind"]["Fun"].as_u64().ok_or(ORDER)? as l::Id;
        declared(source, target)?;
        if drop["place"] != *normal.task
            || !releases.accepts(task_adt, &drop["fn_ptr"], &drop["kind"], normal.bound)?
        {
            return Err(ORDER.into());
        }
        outgoing(&drop["on_unwind"], &exits, &terminate)?;
        exits_then(rest, &exits, &json!("UnwindResume"))?;
        Ok(drop["fn_ptr"].clone())
    };
    if check_task_release(&release_drop["on_unwind"])?
        != check_task_release(&append["kind"]["Call"]["on_unwind"])?
    {
        return Err(ORDER.into());
    }
    // On push success the exact source Move and normal ends retire Task,
    // vector and unit before the checked increment. No allocation is live at
    // that potentially trapping arithmetic, and the borrowed Model stays live.
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Event {
    Live(l::Id),
    Dead(l::Id),
    Action(u64),
}

fn normal_events(block: &Value, tracked: &[l::Id], expected: &[Event]) -> Result<()> {
    let rows = block["statements"].as_array().ok_or(ORDER)?;
    let found = rows.iter().filter_map(|row| {
        let kind = &row["kind"];
        if let Some(local) = kind["StorageLive"].as_u64().map(|id| id as l::Id) {
            return tracked.contains(&local).then_some(Event::Live(local));
        }
        if let Some(local) = kind["StorageDead"].as_u64().map(|id| id as l::Id) {
            return tracked.contains(&local).then_some(Event::Dead(local));
        }
        row["id"]
            .as_u64()
            .map(Event::Action)
            .filter(|marker| expected.contains(marker))
    });
    if !found.eq(expected.iter().copied()) {
        return Err(ORDER.into());
    }
    Ok(())
}

fn outgoing(block: &Value, exits: &[l::Id], terminal: &Value) -> Result<()> {
    exits_then(
        block["statements"].as_array().ok_or(ORDER)?,
        exits,
        terminal,
    )
}

fn exits_then(rows: &[Value], exits: &[l::Id], terminal: &Value) -> Result<()> {
    if rows.len() != exits.len() + 1
        || !rows
            .iter()
            .zip(exits)
            .all(|(row, local)| row["kind"] == json!({"StorageDead":local}))
        || !rows.last().is_some_and(|row| row["kind"] == *terminal)
    {
        return Err(ORDER.into());
    }
    Ok(())
}
