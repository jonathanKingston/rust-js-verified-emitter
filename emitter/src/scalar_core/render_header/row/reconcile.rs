use super::*;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Reconcile {
    pub(crate) declaration: l::Id,
    pub(crate) element: l::Id,
    pub(crate) task: l::Id,
    pub(crate) id_field: usize,
    /// Candidate comparison, reverse comparison, insertion, append.
    pub(crate) id_reads: [l::Id; 4],
    pub(crate) item_id: Effect,
    pub(crate) skip_next: Effect,
    pub(crate) remove: Effect,
    pub(crate) insert_new: Site,
    pub(crate) insert_before: Effect,
    pub(crate) insert_update: Site,
    pub(crate) same_update: Site,
    pub(crate) same_next: Effect,
    pub(crate) append_new: Site,
    pub(crate) append: Effect,
    pub(crate) append_update: Site,
}

pub(crate) fn check<'s>(
    source: &'s l::Source,
    declaration: &'s l::Declaration,
    view: &LiveView<'s>,
    header: &Header<'s>,
    producers: &Producers<'s>,
    records: &RecordContext<'s>,
    authorities: &Authorities<'_>,
) -> Result<Reconcile> {
    let mut cx = Context::new(source, records, authorities.header)?;
    cx.consumers = producers.consumers;
    require(
        std::ptr::eq(cx.decl(declaration.def_id)?, declaration)
            && std::ptr::eq(cx.decl(view.declaration().def_id)?, view.declaration())
            && std::ptr::eq(
                &cx.decl(producers.new.declaration)?.body,
                producers.new_original,
            )
            && std::ptr::eq(
                &cx.decl(producers.update.declaration)?.body,
                producers.update_original,
            ),
    )?;
    let frame = Frame::new(declaration, 4, 2)?;
    let option = frame.ty(4)?;
    require(frame.ty(0)? == option && frame.ty(3)? == &bool_ty())?;
    let adt: l::Untagged<l::Type> = serde_json::from_value(option.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = adt.get() else {
        return Err(SHAPE.into());
    };
    let element = &frame.ty(1)?["Untagged"]["Ref"][1];
    let task_type = &frame.ty(2)?["Untagged"]["Ref"][1];
    let base: l::Untagged<l::Type> = serde_json::from_value(element.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(base) = base.get() else {
        return Err(SHAPE.into());
    };
    let record = nominal(element)?;
    let task = nominal(task_type)?;
    require(
        records
            .optional_payload(adt)?
            .is_some_and(|payload| matches!(payload.get(),l::Type::Adt(found) if found == base))
            && record == header.element
            && record == producers.new.element
            && task == view.roles().task
            && task == producers.update.task,
    )?;
    let field_index = view.roles().clone.fields[0].field;
    let list = project(&frame.place(1)?, json!("Deref"), element);
    let task_reference = project(&frame.place(2)?, json!("Deref"), task_type);
    let task_id = field(&task_reference, field_index, &u32_ty());
    let editing = frame.place(3)?;
    let candidate = frame.place(4)?;

    let mut root = Steps::new(frame.root);
    let loop_row = root.next()?;
    let loop_body = &loop_row["kind"]["Loop"];
    let mut cycle = Steps::new(rows(loop_body)?);
    let [mut none, mut some] = lookup::option_arms(cycle.next()?, &candidate)?;
    cycle.done()?;
    require(none.next()?["kind"] == json!({"Break":0}))?;
    none.done()?;
    let current = frame.use_(
        some.next()?,
        move_(&project(&candidate, json!({"Field":[1,0]}), element)),
        element,
    )?;

    let edge =
        |call: &Call<'s>| frame.end_storage(call.unwind, &[4, 3, 2, 1], &json!("UnwindResume"));
    let node = frame.unit_loan(some.next()?, current)?;
    let item_id = frame.call(some.next()?, &[move_(node)], 1)?;
    cx.leaf(&item_id, authorities.item_id, 1, &Output::ScalarU32, record)?;
    edge(&item_id)?;
    let node_id = frame.copy(some.next()?, item_id.out, &cx.u32_copy)?;
    let first = some.next()?;
    let first_task = frame.copy(first, &task_id, &cx.u32_copy)?;
    let should_skip = frame.compare(some.next()?, "Lt", node_id, move_(first_task))?;
    let [mut skip, mut use_current] = bool_switch(some.next()?, should_skip)?;
    skip.done()?;

    let second = use_current.next()?;
    let later_task = frame.copy(second, &task_id, &cx.u32_copy)?;
    let node_id = frame.copy(use_current.next()?, item_id.out, &cx.u32_copy)?;
    let insert = frame.compare(use_current.next()?, "Lt", later_task, move_(node_id))?;
    let [mut before, mut same] = bool_switch(use_current.next()?, insert)?;

    let new = |steps: &mut Steps<'s>| -> Result<(&'s Value, Call<'s>)> {
        let read = steps.next()?;
        let id = frame.copy(read, &task_id, &cx.u32_copy)?;
        let new = frame.call(steps.next()?, &[move_(id)], 0)?;
        require(new.target == producers.new.declaration && &new.out["ty"] == element)?;
        edge(&new)?;
        Ok((read, new))
    };
    let borrowed_element = |steps: &mut Steps<'s>, place: &Value| -> Result<&'s Value> {
        let first = frame.unit_loan(steps.next()?, place)?;
        frame.unit_loan(steps.next()?, &project(first, json!("Deref"), element))
    };
    let update = |steps: &mut Steps<'s>, row: &Value| -> Result<Call<'s>> {
        let handle = borrowed_element(steps, row)?;
        let task = frame.unit_loan(steps.next()?, &task_reference)?;
        let flag = frame.copy(steps.next()?, &editing, &cx.bool_copy)?;
        let call = frame.call(steps.next()?, &[move_(handle), move_(task), move_(flag)], 2)?;
        require(
            call.target == producers.update.declaration
                && call.out["ty"] == cx.decl(call.target)?.signature["output"],
        )?;
        edge(&call)?;
        Ok(call)
    };
    let advance = |steps: &mut Steps<'s>| -> Result<Call<'s>> {
        let handle = frame.unit_loan(steps.next()?, current)?;
        let call = frame.call(steps.next()?, &[move_(handle)], 1)?;
        cx.leaf(
            &call,
            authorities.next,
            1,
            &Output::OptionalRecord {
                record,
                helper: header.required.optional_helper,
            },
            record,
        )?;
        require(&call.out["ty"] == option)?;
        edge(&call)?;
        Ok(call)
    };

    let (insertion_read, new_before) = new(&mut before)?;
    let owner = frame.unit_loan(before.next()?, &list)?;
    let inserted = borrowed_element(&mut before, new_before.out)?;
    let anchor = borrowed_element(&mut before, current)?;
    let insert_before = frame.call(
        before.next()?,
        &[move_(owner), move_(inserted), move_(anchor)],
        3,
    )?;
    handles(&cx, &insert_before, authorities.insert_before, 3, record)?;
    edge(&insert_before)?;
    cx.done(&frame, &mut before, &insert_before, &[4, 3, 2, 1])?;
    let insert_update = update(&mut before, new_before.out)?;
    let current_move = frame.use_(before.next()?, move_(current), element)?;
    option_result(&frame, before.next()?, option, 1, &[move_(current_move)])?;
    before.done()?;

    let same_update = update(&mut same, current)?;
    let same_next = advance(&mut same)?;
    require(local(same_next.out)? == 0)?;
    same.done()?;
    require(use_current.next()?["kind"] == "Return")?;
    use_current.done()?;

    let skip_next = advance(&mut some)?;
    require(frame.use_(some.next()?, move_(skip_next.out), option)? == &candidate)?;
    let handle = frame.unit_loan(some.next()?, current)?;
    let remove = frame.call(some.next()?, &[move_(handle)], 1)?;
    cx.leaf(&remove, authorities.remove, 1, &Output::Unit, record)?;
    edge(&remove)?;
    require(some.next()?["kind"] == json!({"Continue":0}))?;
    some.done()?;

    let (append_read, new_after) = new(&mut root)?;
    let owner = frame.unit_loan(root.next()?, &list)?;
    let added = borrowed_element(&mut root, new_after.out)?;
    let append = frame.call(root.next()?, &[move_(owner), move_(added)], 2)?;
    handles(&cx, &append, authorities.append, 2, record)?;
    edge(&append)?;
    cx.done(&frame, &mut root, &append, &[4, 3, 2, 1])?;
    let append_update = update(&mut root, new_after.out)?;
    option_result(&frame, root.next()?, option, 0, &[])?;
    require(root.next()?["kind"] == "Return")?;
    root.done()?;
    frame.check_single_loop(loop_row, 4, 4)?;

    Ok(Reconcile {
        declaration: declaration.def_id,
        element: record,
        task,
        id_field: field_index,
        id_reads: [
            id(&first["id"])?,
            id(&second["id"])?,
            id(&insertion_read["id"])?,
            id(&append_read["id"])?,
        ],
        item_id: effect(&item_id, authorities.item_id),
        skip_next: effect(&skip_next, authorities.next),
        remove: effect(&remove, authorities.remove),
        insert_new: (&new_before).into(),
        insert_before: effect(&insert_before, authorities.insert_before),
        insert_update: (&insert_update).into(),
        same_update: (&same_update).into(),
        same_next: effect(&same_next, authorities.next),
        append_new: (&new_after).into(),
        append: effect(&append, authorities.append),
        append_update: (&append_update).into(),
    })
}

fn option_result(
    frame: &Frame<'_>,
    row: &Value,
    option: &Value,
    tag: usize,
    inputs: &[Value],
) -> Result<()> {
    let (dest, value) = frame.assign(row)?;
    require(
        local(dest)? == 0
            && &dest["ty"] == option
            && *value == json!({"Aggregate":[{"Adt":[option["Untagged"]["Adt"],tag,null]},inputs]}),
    )
}

fn handles(
    cx: &Context<'_, '_>,
    call: &Call<'_>,
    host: l::Id,
    inputs: usize,
    record: l::Id,
) -> Result<()> {
    if cx.consumers.is_some() {
        return checked::link(cx, call, host, inputs, record);
    }
    let declaration = cx.decl(call.target)?;
    let leaf = readonly_host_leaf::check(cx.source, declaration, cx.records)?;
    let expected: Vec<_> = std::iter::once(Input::ReceiverField(0))
        .chain((1..inputs).map(|argument| Input::ArgumentField { argument, field: 0 }))
        .collect();
    require(
        call.out["ty"] == declaration.signature["output"]
            && leaf.receiver == record
            && leaf.host == host
            && leaf.result == Output::Unit
            && leaf.arguments == expected
            && leaf.static_text_argument.is_none(),
    )
}

#[cfg(test)]
mod tests;
