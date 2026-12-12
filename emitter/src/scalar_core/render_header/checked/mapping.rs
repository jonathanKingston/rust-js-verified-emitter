//! Check the complete host Result map, including forwarding the original
//! error and all conditional releases of the moved product and result.
use super::*;
pub(super) fn payload<'a>(
    cx: &Context<'_, '_>,
    result: &'a Value,
    ok: &Value,
) -> Result<&'a Value> {
    let ty: l::Untagged<l::Type> = serde_json::from_value(result.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = ty.get() else {
        return Err(SHAPE.into());
    };
    let types = &result["Untagged"]["Adt"]["generics"]["types"];
    require(cx.records.result_payloads(adt)?.is_some() && types[0] == *ok)?;
    Ok(&types[1])
}

fn construct(frame: &Frame<'_>, row: &Value, tag: usize, value: &Value) -> Result<()> {
    let out = frame.place(0)?;
    require(
        row["kind"]
            == json!({"Assign":[out,{"Aggregate":[{"Adt":[out["ty"]["Untagged"]["Adt"],tag,null]},[move_(value)]]}]}),
    )
}

fn quiet(plan: &optional_drops::Plan, block: &l::Block) -> Result<()> {
    for stmt in &block.statements {
        match &stmt.kind {
            l::StatementKind::Drop { .. } => require(plan.is_elidable_drop(stmt))?,
            l::StatementKind::Switch(s) => {
                for branch in &s.branches {
                    quiet(plan, branch)?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

pub(in crate::scalar_core::render_header) fn check(
    cx: &Context<'_, '_>,
    caller: &Call<'_>,
    host: l::Id,
    ok_ty: &Value,
    helper: Option<l::Id>,
    parent: Option<&Value>,
) -> Result<()> {
    let declaration = cx.decl(caller.target)?;
    let n = 1 + usize::from(parent.is_some());
    let frame = match parent {
        None => Frame::new(declaration, n, n)?,
        Some(ty) => Frame::method(declaration, n, n, ty, false)?,
    };
    let mut steps = Steps::new(frame.root);
    let out = frame.ty(0)?;
    require(out == &caller.out["ty"])?;
    let error = payload(cx, out, ok_ty)?;
    let slots: Vec<_> = (1..=n).rev().collect();
    let mut inputs = Vec::new();
    if let Some(ty) = parent {
        frame.ref_type(frame.ty(1)?, ty)?;
        let parent = project(&frame.place(1)?, json!("Deref"), ty);
        inputs.push(move_(frame.copy(
            steps.next()?,
            &field(&parent, 0, &u32_ty()),
            &cx.u32_copy,
        )?));
    } else if helper.is_some() {
        inputs.push(u32_value(0));
    }
    let text = frame.text_loan(steps.next()?, &frame.place(n)?)?;
    inputs.push(move_(text));
    let raw = frame.call(steps.next()?, &inputs, 1)?;
    require(
        raw.target == host
            && cx.records.host_regions.get(&host) == Some(&1)
            && raw.out["ty"] == cx.decl(host)?.signature["output"]
            && error == payload(cx, &raw.out["ty"], &u32_ty())?,
    )?;
    frame.end_storage(raw.unwind, &slots, &json!("UnwindResume"))?;
    let [mut ok, mut err] = lookup::option_arms(steps.next()?, raw.out)?;
    let handle = frame.copy(
        ok.next()?,
        &project(raw.out, json!({"Field":[0,0]}), &u32_ty()),
        &cx.u32_copy,
    )?;
    let word = frame.copy(ok.next()?, handle, &cx.u32_copy)?;
    let mapped = if let Some(helper) = helper {
        let call = frame.call(ok.next()?, &[move_(word)], 0)?;
        require(call.target == helper && &call.out["ty"] == ok_ty)?;
        cleanup(cx, &frame, call.unwind, raw.out, &slots)?;
        call.out
    } else {
        let (dest, aggregate) = frame.assign(ok.next()?)?;
        require(
            &dest["ty"] == ok_ty
                && *aggregate
                    == json!({"Aggregate":[{"Adt":[ok_ty["Untagged"]["Adt"],null,null]},[move_(word)]]}),
        )?;
        dest
    };
    construct(&frame, ok.next()?, 0, mapped)?;
    ok.done()?;
    let received = frame.use_(
        err.next()?,
        move_(&project(raw.out, json!({"Field":[1,0]}), error)),
        error,
    )?;
    let forwarded = frame.use_(err.next()?, move_(received), error)?;
    construct(&frame, err.next()?, 1, forwarded)?;
    let first = &err.next()?["kind"]["Drop"];
    let second = &err.next()?["kind"]["Drop"];
    require(&first["place"] == forwarded && &second["place"] == received)?;
    unwind(&frame, &first["on_unwind"], &[received, raw.out], &slots)?;
    unwind(&frame, &second["on_unwind"], &[raw.out], &slots)?;
    err.done()?;
    let drop = &steps.next()?["kind"]["Drop"];
    require(drop["place"] == *raw.out && steps.next()?["kind"] == "Return")?;
    steps.done()?;
    frame.end_storage(&drop["on_unwind"], &slots, &json!("UnwindResume"))?;
    let body: l::StructuredBody = serde_json::from_value(frame.raw.clone()).map_err(|_| SHAPE)?;
    let plan = optional_drops::Plan::build(&body, &declaration.body, cx.records, None)?;
    quiet(&plan, &body.body)?;
    frame.check_released_scope(n, &[forwarded, received, raw.out])
}
