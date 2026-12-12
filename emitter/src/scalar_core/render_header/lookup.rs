use super::*;
use crate::scalar_core::literal_panic;

pub(super) fn check<'s>(
    cx: &Context<'_, 's>,
    declaration: l::Id,
    element: &Value,
    option: &Value,
    optional_helper: l::Id,
) -> Result<Required<'s>> {
    let required = cx.decl(declaration)?;
    let frame = Frame::new(required, 1, 1)?;
    require(frame.ty(0)? == element)?;
    let mut steps = Steps::new(frame.root);
    let selector = frame.text_loan(steps.next()?, &frame.place(1)?)?;
    let query = frame.call(steps.next()?, &[move_(selector)], 1)?;
    if cx.consumers.is_none() {
        require(&query.out["ty"] == option)?;
        query_wrapper(cx, query.target, optional_helper, option)?;
    } else {
        checked::mapping::check(
            cx,
            &query,
            cx.hosts.query,
            option,
            Some(optional_helper),
            None,
        )?;
    }

    let missing_message = finish(cx, required, &frame, &mut steps, &query, option, 1)?;
    Ok(Required {
        declaration,
        query_wrapper: query.target,
        query_host: cx.hosts.query,
        optional_helper,
        missing_message,
    })
}

pub(super) fn child<'s>(
    cx: &Context<'_, 's>,
    declaration: l::Id,
    element: &Value,
    option: &Value,
    optional_helper: l::Id,
) -> Result<Required<'s>> {
    let child = cx.decl(declaration)?;
    let frame = Frame::new(child, 2, 2)?;
    require(frame.ty(0)? == element)?;
    frame.ref_type(frame.ty(1)?, element)?;
    let mut steps = Steps::new(frame.root);
    let handle = frame.unit_loan(
        steps.next()?,
        &project(&frame.place(1)?, json!("Deref"), element),
    )?;
    let selector = frame.text_loan(steps.next()?, &frame.place(2)?)?;
    let query = frame.call(steps.next()?, &[move_(handle), move_(selector)], 2)?;
    if cx.consumers.is_some() {
        checked::mapping::check(
            cx,
            &query,
            cx.hosts.query,
            option,
            Some(optional_helper),
            Some(element),
        )?;
    } else {
        require(&query.out["ty"] == option)?;
        let record = nominal(element)?;
        cx.leaf(
            &query,
            cx.hosts.query,
            2,
            &Output::OptionalRecord {
                record,
                helper: optional_helper,
            },
            record,
        )?;
    }
    let missing_message = finish(cx, child, &frame, &mut steps, &query, option, 2)?;
    Ok(Required {
        declaration,
        query_wrapper: query.target,
        query_host: cx.hosts.query,
        optional_helper,
        missing_message,
    })
}

fn finish<'s>(
    cx: &Context<'_, 's>,
    declaration: &'s l::Declaration,
    frame: &Frame<'s>,
    steps: &mut Steps<'s>,
    query: &Call<'s>,
    option: &Value,
    arguments: usize,
) -> Result<&'s str> {
    let element = frame.ty(0)?;
    let found = cx
        .consumers
        .map(|c| checked::consume(cx, frame, steps, query, c.found, option))
        .transpose()?;
    let output = found.as_ref().map_or(query.out, |call| call.out);
    let [mut none, mut some] = option_arms(steps.next()?, output)?;
    none.done()?;
    let payload = frame.use_(
        some.next()?,
        move_(&project(output, json!({"Field":[1,0]}), element)),
        element,
    )?;
    require(
        local(frame.use_(some.next()?, move_(payload), element)?)? == 0
            && some.next()?["kind"] == "Return",
    )?;
    some.done()?;

    let (message, missing_message) = frame.literal(steps.next()?, cx.records)?;
    let constructor = frame.call(steps.next()?, &[move_(message)], 1)?;
    let panic = steps.next()?;
    steps.done()?;
    let typed: l::StructuredBody = serde_json::from_value(frame.raw.clone()).map_err(|_| SHAPE)?;
    let plan = literal_panic::Plan::build(
        &typed,
        cx.source,
        &declaration.body,
        &cx.declarations,
        cx.records,
    )?;
    let unwrap_panic = |stmts: &[l::Statement]| -> Result<()> {
        let [
            _,
            ..,
            l::Statement {
                kind: l::StatementKind::Call(make),
            },
            l::Statement {
                kind: l::StatementKind::Panic(end),
            },
        ] = stmts
        else {
            return Err(SHAPE.into());
        };
        require(plan.constructor(make) && plan.panic(end))
    };
    unwrap_panic(&typed.body.statements)?;
    let panic = &panic["kind"]["Panic"];
    require(panic["call"]["args"] == json!([move_(constructor.out)]))?;
    let mut slots = vec![local(constructor.out)?];
    slots.extend((1..=arguments).rev());
    slots.push(local(message)?);
    if let Some(found) = found {
        checked::cleanup(cx, frame, found.unwind, query.out, &slots)?;
    }
    for edge in [query.unwind, constructor.unwind, &panic["on_unwind"]] {
        frame.end_storage(edge, &slots, &json!("UnwindResume"))?;
    }
    frame.check_scope(frame.root, arguments, &[])?;
    Ok(missing_message)
}

fn query_wrapper(
    cx: &Context<'_, '_>,
    id: l::Id,
    optional_helper: l::Id,
    option: &Value,
) -> Result<()> {
    let frame = Frame::new(cx.decl(id)?, 1, 1)?;
    require(frame.ty(0)? == option)?;
    let mut steps = Steps::new(frame.root);
    let text = frame.text_loan(steps.next()?, &frame.place(1)?)?;
    let query = frame.call(steps.next()?, &[u32_value(0), move_(text)], 1)?;
    let checked = cx.decl(query.target)?;
    let text_type = &text["ty"]["Untagged"]["Ref"][1];
    require(
        query.target == cx.hosts.query
            && cx.records.host_regions.get(&query.target) == Some(&1)
            && query.out["ty"] == u32_ty()
            && checked.item_meta.is_local
            && checked.item_meta.is_extern
            && checked.body.get("Extern").is_some()
            && checked.signature
                == json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
            "inputs":[u32_ty(),{"Untagged":{"Ref":[{"Var":{"Free":0}},text_type,"Shared"]}}],
            "output":u32_ty()}),
    )?;
    let call = frame.call(steps.next()?, &[move_(query.out)], 0)?;
    require(
        call.target == optional_helper
            && local(call.out)? == 0
            && steps.next()?["kind"] == "Return",
    )?;
    steps.done()?;
    for edge in [query.unwind, call.unwind] {
        frame.end_storage(edge, &[1], &json!("UnwindResume"))?;
    }
    frame.check_scope(frame.root, 1, &[])
}

pub(super) fn option_arms<'s>(statement: &'s Value, place: &Value) -> Result<[Steps<'s>; 2]> {
    let option = &place["ty"];
    let switch = &statement["kind"]["Switch"];
    let criteria = [0, 1].map(|variant| {
        json!([{"Untagged":{
        "kind":{"Discriminant":[option["Untagged"]["Adt"],variant]},
        "ty":{"Untagged":{"Scalar":{"Integer":{"Signed":"Isize"}}}}
    }},variant])
    });
    require(
        switch["data"]
            == json!({"scrutinee":{"Discriminant":place},"branches":criteria,"fallback":null}),
    )?;
    let Some([none, some]) = switch["branches"].as_array().map(Vec::as_slice) else {
        return Err(SHAPE.into());
    };
    Ok([Steps::new(rows(none)?), Steps::new(rows(some)?)])
}
