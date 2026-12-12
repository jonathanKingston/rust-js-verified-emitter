//! Source witnesses for the adjacent private row helper bodies.
use super::*;

pub(crate) mod reconcile;

pub(crate) struct Authorities<'a> {
    pub(crate) header: &'a Hosts,
    pub(crate) create: l::Id,
    pub(crate) set_id: l::Id,
    pub(crate) set_markup: l::Id,
    pub(crate) set_value: l::Id,
    pub(crate) focus: l::Id,
    pub(crate) item_id: l::Id,
    pub(crate) append: l::Id,
    pub(crate) insert_before: l::Id,
    pub(crate) next: l::Id,
    pub(crate) remove: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Effect {
    pub(crate) site: Site,
    pub(crate) host: l::Id,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct NewRow<'s> {
    pub(crate) declaration: l::Id,
    pub(crate) element: l::Id,
    pub(crate) tag: &'s str,
    pub(crate) markup: &'s str,
    pub(crate) create: Effect,
    pub(crate) set_id: Effect,
    pub(crate) set_markup: Effect,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Child<'s> {
    pub(crate) site: Site,
    pub(crate) selector: &'s str,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct UpdateRow<'s> {
    pub(crate) declaration: l::Id,
    pub(crate) task: l::Id,
    pub(crate) done_field: usize,
    pub(crate) title_field: usize,
    pub(crate) class_key: &'s str,
    /// Within each editing branch: completed first, then not completed.
    /// The editing branch comes first.
    pub(crate) classes: [[&'s str; 2]; 2],
    pub(crate) class_read_sites: [l::Id; 2],
    pub(crate) class: Effect,
    pub(crate) title_read: l::Id,
    pub(crate) title_view: Site,
    pub(crate) child: Required<'s>,
    pub(crate) toggle: Child<'s>,
    pub(crate) checked_read: l::Id,
    pub(crate) checked: Effect,
    pub(crate) label_key: &'s str,
    pub(crate) label_attribute: Effect,
    pub(crate) label: Child<'s>,
    pub(crate) label_text: Effect,
    pub(crate) edit: Child<'s>,
    pub(crate) edit_value: Effect,
    pub(crate) focus: Effect,
    pub(crate) scroll: Option<(Effect, [u32; 4])>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Producers<'s> {
    consumers: Option<checked::Consumers>,
    new_original: &'s Value,
    update_original: &'s Value,
    pub(crate) new: NewRow<'s>,
    pub(crate) update: UpdateRow<'s>,
}

pub(crate) fn producers<'s>(
    source: &'s l::Source,
    declarations: [&'s l::Declaration; 2],
    view: &LiveView<'s>,
    header: &Header<'s>,
    records: &RecordContext<'s>,
    authority: &Authorities<'_>,
) -> Result<Producers<'s>> {
    with_results(source, declarations, view, header, records, authority, None)
}

pub(crate) fn with_results<'s>(
    source: &'s l::Source,
    declarations: [&'s l::Declaration; 2],
    view: &LiveView<'s>,
    header: &Header<'s>,
    records: &RecordContext<'s>,
    authority: &Authorities<'_>,
    consumers: Option<checked::Consumers>,
) -> Result<Producers<'s>> {
    let mut cx = Context::new(source, records, authority.header)?;
    cx.consumers = consumers;
    let [new, update] = declarations;
    require([new, update, view.declaration()].into_iter().all(|decl| {
        cx.decl(decl.def_id)
            .is_ok_and(|original| std::ptr::eq(original, decl))
    }))?;
    let roles = view.roles();
    let new = new_row(&cx, new, header.element, authority)?;
    let update = update_row(&cx, update, view, header, authority)?;
    require(update.task == roles.task)?;
    Ok(Producers {
        consumers,
        new_original: &declarations[0].body,
        update_original: &declarations[1].body,
        new,
        update,
    })
}

fn effect(call: &Call<'_>, host: l::Id) -> Effect {
    Effect {
        site: call.into(),
        host,
    }
}

fn new_row<'s>(
    cx: &Context<'_, 's>,
    declaration: &'s l::Declaration,
    record: l::Id,
    authority: &Authorities<'_>,
) -> Result<NewRow<'s>> {
    let frame = Frame::new(declaration, 1, 0)?;
    let element = frame.ty(0)?;
    require(nominal(element)? == record && frame.ty(1)? == &u32_ty())?;
    let adt: l::Untagged<l::Type> = serde_json::from_value(element.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = adt.get() else {
        return Err(SHAPE.into());
    };
    Releases::require_trivial_element(cx.source, cx.records, adt)?;
    let mut steps = Steps::new(frame.root);
    let (tag_borrow, tag) = frame.literal(steps.next()?, cx.records)?;
    let tag_arg = frame.text_loan(steps.next()?, tag_borrow)?;
    let create = frame.call(steps.next()?, &[move_(tag_arg)], 1)?;
    let (node, failure) = if cx.consumers.is_some() {
        let (node, fail) = checked::creation::check(
            cx,
            &frame,
            declaration,
            &mut steps,
            &create,
            authority.create,
        )?;
        (node, Some(fail))
    } else {
        require(&create.out["ty"] == element)?;
        check_create(cx, &create, element, authority.create)?;
        (create.out, None)
    };

    let handle = frame.unit_loan(steps.next()?, node)?;
    let id = frame.copy(steps.next()?, &frame.place(1)?, &cx.u32_copy)?;
    let set_id = frame.call(steps.next()?, &[move_(handle), move_(id)], 1)?;
    cx.leaf(&set_id, authority.set_id, 2, &Output::Unit, record)?;
    let handle = frame.unit_loan(steps.next()?, node)?;
    let (markup_arg, markup) = frame.literal(steps.next()?, cx.records)?;
    let set_markup = frame.call(steps.next()?, &[move_(handle), move_(markup_arg)], 1)?;
    let markup_decl = cx.decl(set_markup.target)?;
    let markup_leaf = readonly_host_leaf::check(cx.source, markup_decl, cx.records)?;
    require(
        set_markup.out["ty"] == markup_decl.signature["output"]
            && markup_leaf.host == authority.set_markup
            && markup_leaf.receiver == record
            && markup_leaf.result == Output::Unit
            && markup_leaf.arguments == [Input::ReceiverField(0), Input::Argument(1)]
            && markup_leaf.static_text_argument == Some(1),
    )?;
    require(
        local(frame.use_(steps.next()?, move_(node), element)?)? == 0
            && steps.next()?["kind"] == "Return",
    )?;
    steps.done()?;
    let mut slots = vec![1, local(markup_arg)?];
    if let Some(failure) = failure {
        slots = Vec::from(failure.slots(local(markup_arg)?));
        failure.check(cx, &frame, create.out, &slots)?;
    }
    for call in [&create, &set_id, &set_markup] {
        frame.end_storage(call.unwind, &slots, &json!("UnwindResume"))?;
    }
    if cx.consumers.is_some() {
        frame.check_released_scope(1, &[create.out])?;
    } else {
        frame.check_scope(frame.root, 1, &[])?;
    }
    Ok(NewRow {
        declaration: declaration.def_id,
        element: record,
        tag,
        markup,
        create: effect(&create, authority.create),
        set_id: effect(&set_id, authority.set_id),
        set_markup: effect(&set_markup, authority.set_markup),
    })
}

fn check_create(
    cx: &Context<'_, '_>,
    caller: &Call<'_>,
    element: &Value,
    authority: l::Id,
) -> Result<()> {
    let frame = Frame::new(cx.decl(caller.target)?, 1, 1)?;
    require(frame.ty(0)? == element)?;
    let mut steps = Steps::new(frame.root);
    let text = frame.text_loan(steps.next()?, &frame.place(1)?)?;
    let call = frame.call(steps.next()?, &[move_(text)], 1)?;
    let declaration = cx.decl(authority)?;
    let str_ty = &text["ty"]["Untagged"]["Ref"][1];
    require(
        call.target == authority
            && cx.records.host_regions.get(&authority) == Some(&1)
            && declaration.item_meta.is_local
            && declaration.item_meta.is_extern
            && declaration.body.get("Extern").is_some()
            && call.out["ty"] == u32_ty()
            && declaration.signature
                == json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
             "inputs":[{"Untagged":{"Ref":[{"Var":{"Free":0}},str_ty,"Shared"]}}],"output":u32_ty()}),
    )?;
    frame.end_storage(call.unwind, &[1], &json!("UnwindResume"))?;
    let (dest, value) = frame.assign(steps.next()?)?;
    require(
        local(dest)? == 0
            && *value
                == json!({"Aggregate":[
                   {"Adt":[element["Untagged"]["Adt"],null,null]},[move_(call.out)]
                ]})
            && steps.next()?["kind"] == "Return",
    )?;
    steps.done()?;
    frame.check_scope(frame.root, 1, &[])
}

fn update_row<'s>(
    cx: &Context<'_, 's>,
    declaration: &'s l::Declaration,
    view: &LiveView<'s>,
    header: &Header<'s>,
    authority: &Authorities<'_>,
) -> Result<UpdateRow<'s>> {
    let frame = Frame::new(declaration, 3, 2)?;
    let element = &frame.ty(1)?["Untagged"]["Ref"][1];
    let task_type = &frame.ty(2)?["Untagged"]["Ref"][1];
    let task = nominal(task_type)?;
    require(
        nominal(element)? == header.element
            && task == view.roles().task
            && frame.ty(3)? == &bool_ty(),
    )?;
    let mut types = cx
        .source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|declaration| declaration.def_id == task);
    let task_type_decl = types.next().ok_or(SHAPE)?;
    require(types.next().is_none())?;
    let [_, done_field, title_field] = view.roles().clone.fields.map(|read| read.field);
    let title_type = &task_type_decl.kind["Struct"][title_field]["ty"];
    let original_task = project(&frame.place(2)?, json!("Deref"), task_type);
    let original_handle = project(&frame.place(1)?, json!("Deref"), element);
    let done = field(&original_task, done_field, &bool_ty());
    let title = field(&original_task, title_field, title_type);
    let editing = frame.place(3)?;
    let mut steps = Steps::new(frame.root);
    let tested = frame.copy(steps.next()?, &editing, &cx.bool_copy)?;
    let [mut yes, mut no] = bool_switch(steps.next()?, tested)?;
    let (editing_class, editing_values, editing_read) = class_pair(cx, &frame, &mut yes, &done)?;
    yes.done()?;
    let (normal_class, normal_values, normal_read) = class_pair(cx, &frame, &mut no, &done)?;
    require(frame.text_loan(no.next()?, normal_class)? == editing_class)?;
    no.done()?;
    let handle = frame.unit_loan(steps.next()?, &original_handle)?;
    let (key, class_key) = frame.literal(steps.next()?, cx.records)?;
    let key = frame.text_loan(steps.next()?, key)?;
    let class = frame.text_loan(steps.next()?, editing_class)?;
    let set_class = frame.call(steps.next()?, &[move_(handle), move_(key), move_(class)], 3)?;

    cx.done(&frame, &mut steps, &set_class, &[3, 2, 1])?;
    let title_ref = steps.next()?;
    let title_arg = frame.unit_loan(title_ref, &title)?;
    let title_call = steps.next()?;
    let title_view = frame.call(title_call, &[move_(title_arg)], 1)?;
    let actual: l::CallStatement =
        serde_json::from_value(title_call["kind"]["Call"].clone()).map_err(|_| SHAPE)?;
    require(cx.records.owned_text.validate_as_str_call(&actual, false)?)?;
    frame.end_storage(title_view.unwind, &[3, 2, 1], &json!("UnwindResume"))?;
    let title = title_view.out;
    let child = |steps: &mut Steps<'s>| -> Result<(Call<'s>, Child<'s>)> {
        let parent = frame.unit_loan(steps.next()?, &original_handle)?;
        let (selector, label) = frame.literal(steps.next()?, cx.records)?;
        let text = frame.text_loan(steps.next()?, selector)?;
        let call = frame.call(steps.next()?, &[move_(parent), move_(text)], 2)?;
        require(&call.out["ty"] == element)?;
        frame.end_storage(call.unwind, &[3, 2, 1], &json!("UnwindResume"))?;
        let roles = Child {
            site: (&call).into(),
            selector: label,
        };
        Ok((call, roles))
    };
    let (toggle_node, toggle) = child(&mut steps)?;
    let handle = frame.unit_loan(steps.next()?, toggle_node.out)?;
    let checked_read = steps.next()?;
    let checked_arg = frame.copy(checked_read, &done, &cx.bool_copy)?;
    let checked = frame.call(steps.next()?, &[move_(handle), move_(checked_arg)], 1)?;
    let handle = frame.unit_loan(steps.next()?, toggle_node.out)?;
    let (label, label_key) = frame.literal(steps.next()?, cx.records)?;
    let label = frame.text_loan(steps.next()?, label)?;
    let title_arg = frame.text_loan(steps.next()?, title)?;
    let label_attr = frame.call(
        steps.next()?,
        &[move_(handle), move_(label), move_(title_arg)],
        3,
    )?;

    cx.done(&frame, &mut steps, &label_attr, &[3, 2, 1])?;
    let (label_node, label) = child(&mut steps)?;
    let handle = frame.unit_loan(steps.next()?, label_node.out)?;
    let title_arg = frame.text_loan(steps.next()?, title)?;
    let label_text = frame.call(steps.next()?, &[move_(handle), move_(title_arg)], 2)?;
    let tested = frame.copy(steps.next()?, &editing, &cx.bool_copy)?;
    let [mut yes, mut no] = bool_switch(steps.next()?, tested)?;
    yes.done()?;
    frame.unit_return(&mut no)?;
    let (edit_node, edit) = child(&mut steps)?;
    let handle = frame.unit_loan(steps.next()?, edit_node.out)?;
    let title_arg = frame.text_loan(steps.next()?, title)?;
    let value = frame.call(steps.next()?, &[move_(handle), move_(title_arg)], 2)?;
    let handle = frame.unit_loan(steps.next()?, edit_node.out)?;
    let focus = frame.call(steps.next()?, &[move_(handle)], 1)?;
    cx.done(&frame, &mut steps, &focus, &[3, 2, 1])?;
    let scroll = cx
        .consumers
        .map(|c| checked::scroll::check(cx, &frame, &mut steps, edit_node.out, c.scroll))
        .transpose()?;
    frame.unit_return(&mut steps)?;

    let record = header.element;
    for (call, authority, count) in [
        (&set_class, authority.header.set_attribute, 3),
        (&checked, authority.header.checked, 2),
        (&label_attr, authority.header.set_attribute, 3),
        (&label_text, authority.header.text, 2),
        (&value, authority.set_value, 2),
        (&focus, authority.focus, 1),
    ] {
        let output = if call.site == set_class.site
            || call.site == label_attr.site
            || call.site == focus.site
        {
            cx.effect_output()
        } else {
            Output::Unit
        };
        cx.leaf(call, authority, count, &output, record)?;
        frame.end_storage(call.unwind, &[3, 2, 1], &json!("UnwindResume"))?;
    }
    require(
        toggle.site.declaration == label.site.declaration
            && label.site.declaration == edit.site.declaration,
    )?;
    let option = &cx.decl(header.list.call.declaration)?.signature["output"];
    let child = lookup::child(
        cx,
        toggle.site.declaration,
        element,
        option,
        header.required.optional_helper,
    )?;
    frame.check_scope(frame.root, 3, &[])?;
    Ok(UpdateRow {
        declaration: declaration.def_id,
        task,
        done_field,
        title_field,
        class_key,
        classes: [editing_values, normal_values],
        class_read_sites: [editing_read, normal_read],
        class: effect(&set_class, authority.header.set_attribute),
        title_read: id(&title_ref["id"])?,
        title_view: (&title_view).into(),
        child,
        toggle,
        checked_read: id(&checked_read["id"])?,
        checked: effect(&checked, authority.header.checked),
        label_key,
        label_attribute: effect(&label_attr, authority.header.set_attribute),
        label,
        label_text: effect(&label_text, authority.header.text),
        edit,
        edit_value: effect(&value, authority.set_value),
        focus: effect(&focus, authority.focus),
        scroll,
    })
}

fn class_pair<'s>(
    cx: &Context<'_, 's>,
    frame: &Frame<'s>,
    branch: &mut Steps<'s>,
    done: &Value,
) -> Result<(&'s Value, [&'s str; 2], l::Id)> {
    let source = branch.next()?;
    let test = frame.copy(source, done, &cx.bool_copy)?;
    let [mut completed, mut active] = bool_switch(branch.next()?, test)?;
    let (out, completed_text) = frame.literal(completed.next()?, cx.records)?;
    let (literal, active_text) = frame.literal(active.next()?, cx.records)?;
    require(frame.text_loan(active.next()?, literal)? == out)?;
    completed.done()?;
    active.done()?;
    Ok((out, [completed_text, active_text], id(&source["id"])?))
}

#[cfg(test)]
mod tests;
