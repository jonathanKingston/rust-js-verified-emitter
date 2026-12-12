//! Private four-word options record: a fresh constructor, one enum store,
//! then a shared read. No receiver or pointer may escape the closed sequence.
use super::*;
use row::Effect;
fn constructor(cx: &Context<'_, '_>, call: &Call<'_>) -> Result<[u32; 4]> {
    let ty = &call.out["ty"];
    let id = nominal(ty)?;
    let owners = cx
        .source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id)
        .collect::<Vec<_>>();
    let [owner] = owners.as_slice() else {
        return Err(SHAPE.into());
    };
    let fields = owner.kind["Struct"].as_array().ok_or(SHAPE)?;
    require(
        owner.item_meta.is_local
            && !owner.item_meta.is_extern
            && owner.src == "Normal"
            && owner.item_meta.opacity == "Transparent"
            && fields.len() == 4
            && fields.iter().all(|f| f["ty"] == u32_ty()),
    )?;
    let parsed: l::Untagged<l::Type> = serde_json::from_value(ty.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = parsed.get() else {
        return Err(SHAPE.into());
    };
    Releases::require_trivial_element(cx.source, cx.records, adt)?;
    let frame = Frame::method(cx.decl(call.target)?, 0, 0, ty, false)?;
    let mut steps = Steps::new(frame.root);
    let (dest, aggregate) = frame.assign(steps.next()?)?;
    let mut words = [0u32; 4];
    for (i, out) in words.iter_mut().enumerate() {
        *out = aggregate["Aggregate"][1][i]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1]
            .as_str()
            .ok_or(SHAPE)?
            .parse()
            .map_err(|_| SHAPE)?;
    }
    require(
        local(dest)? == 0
            && &dest["ty"] == ty
            && *aggregate
                == json!({"Aggregate":[{"Adt":[ty["Untagged"]["Adt"],null,null]},words.map(u32_value)]})
            && steps.next()?["kind"] == "Return",
    )?;
    steps.done()?;
    frame.check_scope(frame.root, 0, &[])?;
    Ok(words)
}

fn setter(cx: &Context<'_, '_>, call: &Call<'_>, ty: &Value, choice: &Value) -> Result<usize> {
    let frame = Frame::method(cx.decl(call.target)?, 2, 1, ty, true)?;
    require(
        frame.ty(0)? == &call.out["ty"]
            && &frame.ty(1)?["Untagged"]["Ref"][1] == ty
            && frame.ty(2)? == choice,
    )?;
    let mut steps = Steps::new(frame.root);
    let arg = frame.use_(steps.next()?, move_(&frame.place(2)?), choice)?;
    let (disc, read) = frame.assign(steps.next()?)?;
    require(disc["ty"] == u32_ty() && *read == json!({"Discriminant":arg}))?;
    let store = &steps.next()?["kind"]["Assign"];
    let i = id(&store[0]["kind"]["Projection"][1]["Field"][1])?;
    let base = project(&frame.place(1)?, json!("Deref"), ty);
    require(
        i < 4
            && *store
                == json!([field(&base,i,&u32_ty()),{"UnaryOp":[{"Cast":u32_ty()["Untagged"]},move_(disc)]}]),
    )?;
    frame.unit_return(&mut steps)?;
    // This one projection store is the only non-local destination.
    let [a, b, c, _, _, _, d, _, e, f, g, _] = frame.root else {
        return Err(SHAPE.into());
    };
    require(local(arg)? > 2 && local(disc)? > 2 && arg != disc)?;
    for (row, slot) in [(a, 0), (b, local(disc)?), (c, local(arg)?)] {
        require(row["kind"] == json!({"StorageLive":slot}))?;
    }
    for (row, slot) in [(d, local(arg)?), (e, local(disc)?), (f, 2), (g, 1)] {
        require(row["kind"] == json!({"StorageDead":slot}))?;
    }
    Ok(i)
}

fn invoke(
    cx: &Context<'_, '_>,
    call: &Call<'_>,
    host: l::Id,
    element: &Value,
    options: &Value,
) -> Result<()> {
    let frame = Frame::method(cx.decl(call.target)?, 2, 2, element, false)?;
    require(frame.ty(0)? == &call.out["ty"])?;
    let mut steps = Steps::new(frame.root);
    let mut args = Vec::new();
    for (i, ty, n) in [(1, element, 1), (2, options, 4)] {
        frame.ref_type(frame.ty(i)?, ty)?;
        let base = project(&frame.place(i)?, json!("Deref"), ty);
        for j in 0..n {
            args.push(move_(frame.copy(
                steps.next()?,
                &field(&base, j, &u32_ty()),
                &cx.u32_copy,
            )?));
        }
    }
    let raw = frame.call(steps.next()?, &args, 0)?;
    require(
        raw.target == host
            && cx.records.host_regions.get(&host) == Some(&0)
            && raw.out["ty"] == cx.decl(host)?.signature["output"]
            && raw.out["ty"] == call.out["ty"],
    )?;
    frame.end_storage(raw.unwind, &[2, 1], &json!("UnwindResume"))?;
    frame.unit_return(&mut steps)?;
    frame.check_scope(frame.root, 2, &[])
}

pub(in crate::scalar_core::render_header) fn check<'s>(
    cx: &Context<'_, 's>,
    frame: &Frame<'s>,
    steps: &mut Steps<'s>,
    input: &Value,
    host: l::Id,
) -> Result<(Effect, [u32; 4])> {
    let fresh = frame.call(steps.next()?, &[], 0)?;
    let ty = &fresh.out["ty"];
    let mut words = constructor(cx, &fresh)?;
    let (loan, borrow) = frame.assign(steps.next()?)?;
    let region = &loan["ty"]["Untagged"]["Ref"][0];
    require(
        body_region(region, frame.bound)
            && loan["ty"] == json!({"Untagged":{"Ref":[region,ty,"Mut"]}})
            && borrow["Ref"]["kind"] == "TwoPhaseMut"
            && borrow["Ref"]["place"] == *fresh.out,
    )?;
    let parsed: l::Borrow = serde_json::from_value(borrow["Ref"].clone()).map_err(|_| SHAPE)?;
    crate::llbc_storage_plan::validate_unit_metadata(&parsed)?;
    let (choice, value) = frame.assign(steps.next()?)?;
    let tag = id(&value["Aggregate"][0]["Adt"][1])?;
    require(
        *value == json!({"Aggregate":[{"Adt":[choice["ty"]["Untagged"]["Adt"],tag,null]},[]]}),
    )?;
    let parsed: l::Untagged<l::Type> =
        serde_json::from_value(choice["ty"].clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = parsed.get() else {
        return Err(SHAPE.into());
    };
    let mut enums = Enums::identify(cx.source);
    require(enums.select(adt)?)?;
    let set = frame.call(steps.next()?, &[move_(loan), move_(choice)], 1)?;
    words[setter(cx, &set, ty, &choice["ty"])?] = enums.constructor_tag(adt, tag)?;
    let receiver_step = steps.next()?;
    let receiver = frame.unit_loan(receiver_step, input)?;
    let options = frame.unit_loan(steps.next()?, fresh.out)?;
    let again = frame.unit_loan(steps.next()?, &project(options, json!("Deref"), ty))?;
    let scroll = frame.call(steps.next()?, &[move_(receiver), move_(again)], 2)?;
    require(&scroll.out["ty"] == frame.ty(0)? && scroll.out["ty"] == set.out["ty"])?;
    invoke(cx, &scroll, host, &input["ty"], ty)?;
    for call in [&fresh, &set, &scroll] {
        frame.end_storage(call.unwind, &[3, 2, 1], &json!("UnwindResume"))?;
    }
    let end = frame
        .root
        .iter()
        .position(|s| std::ptr::eq(s, receiver_step))
        .ok_or(SHAPE)?;
    let start = frame
        .root
        .iter()
        .position(|s| s["id"] == set.site)
        .ok_or(SHAPE)?;
    let end_loan = local(loan)?;
    require(frame.root.get(start + 1..end).is_some_and(|rows| {
        rows.iter()
            .any(|s| s["kind"] == json!({"StorageDead":end_loan}))
    }))?;
    // Both shared borrows end before the options record is released.
    let final_call = frame
        .root
        .iter()
        .position(|s| s["id"] == scroll.site)
        .ok_or(SHAPE)?;
    let tail = frame.root.get(final_call + 1..).ok_or(SHAPE)?;
    let close = |place: &Value| -> Result<usize> {
        let slot = local(place)?;
        tail.iter()
            .position(|s| s["kind"] == json!({"StorageDead":slot}))
            .ok_or_else(|| SHAPE.into())
    };
    require(close(again)? < close(options)? && close(options)? < close(fresh.out)?)?;
    Ok((
        Effect {
            site: (&scroll).into(),
            host,
        },
        words,
    ))
}
