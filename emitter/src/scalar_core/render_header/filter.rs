use super::*;

pub(super) fn check<'s>(
    cx: &Context<'_, 's>,
    call: &Call<'s>,
    raw_filter: &Value,
    required: l::Id,
    element: l::Id,
) -> Result<Filters<'s>> {
    let filter: l::Untagged<l::Type> =
        serde_json::from_value(raw_filter.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = filter.get() else {
        return Err(SHAPE.into());
    };
    let declaration = cx.decl(call.target)?;
    let frame = Frame::new(declaration, 1, 0)?;
    require(frame.ty(1)? == raw_filter && &call.out["ty"] == frame.ty(0)?)?;
    let mut steps = Steps::new(frame.root);
    let flags = [
        frame.use_(steps.next()?, bool_value(false), &bool_ty())?,
        frame.use_(steps.next()?, bool_value(false), &bool_ty())?,
        frame.use_(steps.next()?, bool_value(false), &bool_ty())?,
    ];
    let switch = &steps.next()?["kind"]["Switch"];
    let data = &switch["data"];
    let criteria = data["branches"].as_array().ok_or(SHAPE)?;
    let branches = switch["branches"].as_array().ok_or(SHAPE)?;
    let mut enums = Enums::identify(cx.source);
    require(
        enums.select(adt)?
            && *data
                == json!({
                    "scrutinee":{"Discriminant":frame.place(1)?},"branches":criteria,"fallback":null
                })
            && criteria.len() == 3
            && branches.len() == 3,
    )?;
    let known = &enums.layouts[enums.layout(adt)?.ok_or(SHAPE)?.0].discriminants;
    let mut seen = BTreeSet::new();
    let mut tags = BTreeMap::new();
    for criterion in criteria {
        let Some([constant, index]) = criterion.as_array().map(Vec::as_slice) else {
            return Err(SHAPE.into());
        };
        let Some([nominal, variant]) = constant["Untagged"]["kind"]["Discriminant"]
            .as_array()
            .map(Vec::as_slice)
        else {
            return Err(SHAPE.into());
        };
        let tag = enums.constructor_tag(adt, id(variant)?)?;
        require(
            *constant
                == json!({"Untagged":{"kind":{"Discriminant":[nominal,variant]},"ty":u32_ty()}})
                && nominal == &raw_filter["Untagged"]["Adt"]
                && seen.insert(tag),
        )?;
        let mut arm = Steps::new(rows(branches.get(id(index)?).ok_or(SHAPE)?)?);
        let set = frame.use_(arm.next()?, bool_value(true), &bool_ty())?;
        arm.done()?;
        let flag = flags.iter().position(|place| *place == set).ok_or(SHAPE)?;
        require(tags.insert(flag, tag).is_none())?;
    }
    require(known.len() == seen.len() && known.iter().all(|tag| seen.contains(tag)))?;
    let mut arms = Vec::new();
    let mut consumer = None;
    for (index, flag) in flags.into_iter().enumerate() {
        let (literal, selector) = frame.literal(steps.next()?, cx.records)?;
        let text = frame.text_loan(steps.next()?, literal)?;
        let bit = frame.copy(steps.next()?, flag, &cx.bool_copy)?;
        let call = frame.call(steps.next()?, &[move_(text), move_(bit)], 1)?;
        let original = *consumer.get_or_insert(call.target);
        require(call.target == original && &call.out["ty"] == frame.ty(0)?)?;
        frame.end_storage(call.unwind, &[1], &json!("UnwindResume"))?;
        arms.push(FilterArm {
            tag: tags[&index],
            selector,
            call: (&call).into(),
        });
    }
    frame.unit_return(&mut steps)?;
    frame.check_scope(
        frame.root,
        1,
        &flags.map(local).into_iter().collect::<Result<Vec<_>>>()?,
    )?;
    let (required, selected, unselected) =
        select_link(cx, cx.decl(consumer.ok_or(SHAPE)?)?, required, element)?;
    Ok(Filters {
        call: call.into(),
        arms: arms.try_into().map_err(|_| SHAPE)?,
        required,
        set_attribute_host: cx.hosts.set_attribute,
        selected,
        unselected,
    })
}

type Attributes<'s> = [(&'s str, &'s str); 2];

fn select_link<'s>(
    cx: &Context<'_, 's>,
    declaration: &'s l::Declaration,
    required: l::Id,
    element: l::Id,
) -> Result<(Site, Attributes<'s>, Attributes<'s>)> {
    let frame = Frame::new(declaration, 2, 1)?;
    let mut steps = Steps::new(frame.root);
    require(frame.ty(2)? == &bool_ty())?;
    let text = frame.text_loan(steps.next()?, &frame.place(1)?)?;
    let lookup = frame.call(steps.next()?, &[move_(text)], 1)?;
    require(lookup.target == required && nominal(&lookup.out["ty"])? == element)?;
    frame.end_storage(lookup.unwind, &[2, 1], &json!("UnwindResume"))?;
    let selected = frame.copy(steps.next()?, &frame.place(2)?, &cx.bool_copy)?;
    let [mut yes, mut no] = bool_switch(steps.next()?, selected)?;
    yes.done()?;
    let pair = |steps: &mut Steps<'s>| -> Result<(&'s str, &'s str)> {
        let handle = frame.unit_loan(steps.next()?, lookup.out)?;
        let (key, key_text) = frame.literal(steps.next()?, cx.records)?;
        let key = frame.text_loan(steps.next()?, key)?;
        let (value, value_text) = frame.literal(steps.next()?, cx.records)?;
        let value = frame.text_loan(steps.next()?, value)?;
        let call = frame.call(steps.next()?, &[move_(handle), move_(key), move_(value)], 3)?;
        cx.done(&frame, steps, &call, &[2, 1])?;
        frame.end_storage(call.unwind, &[2, 1], &json!("UnwindResume"))?;
        cx.leaf(
            &call,
            cx.hosts.set_attribute,
            3,
            &cx.effect_output(),
            element,
        )?;
        Ok((key_text, value_text))
    };
    let unselected = [pair(&mut no)?, pair(&mut no)?];
    frame.unit_return(&mut no)?;
    let selected = [pair(&mut steps)?, pair(&mut steps)?];
    frame.unit_return(&mut steps)?;
    frame.check_scope(frame.root, 2, &[])?;
    Ok(((&lookup).into(), selected, unselected))
}
