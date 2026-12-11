//! A closed conditional variant of the private bounded traversal. This
//! witness describes source and does not grant a private input capability.
use super::*;
use crate::scalar_core::fieldless_enums::Enums;

#[derive(Debug)]
pub(crate) struct Conditional {
    pub(crate) pointer_width: core_ir::PointerWidth,
    /// Receiver local and the field independently captured by both calls.
    pub(crate) input: (l::Id, usize),
    pub(crate) model: l::Id,
    pub(crate) task: l::Id,
    pub(crate) output_type: l::Id,
    pub(crate) filter_type: l::Id,
    pub(crate) output: l::Id,
    pub(crate) counter: l::Id,
    pub(crate) active: l::Id,
    pub(crate) traversal: Site,
    pub(crate) initializer: Site,
    pub(crate) guard_copy: Site,
    pub(crate) guard_cast: Site,
    pub(crate) comparison: Site,
    pub(crate) guard: Site,
    pub(crate) length_loan: Site,
    pub(crate) length: Site,
    pub(crate) index_loan: Site,
    pub(crate) index_copy: Site,
    pub(crate) index_cast: Site,
    pub(crate) index: Site,
    pub(crate) element_loan: Site,
    pub(crate) completion: FieldRead,
    pub(crate) active_switch: Site,
    pub(crate) active_increment: Site,
    pub(crate) active_advance: Site,
    /// This LLBC marker does not read a JavaScript property.
    pub(crate) enum_mention: Site,
    /// Exhaustive for the Rust enum. The legacy JS switch has no default,
    /// so an unmatched late external value leaves the previous selection intact.
    pub(crate) enum_switch: Site,
    pub(crate) read_show: Site,
    pub(crate) selection_switch: Site,
    pub(crate) reservation: Site,
    pub(crate) clone_loan: Site,
    pub(crate) clone_call: Site,
    pub(crate) clone: CloneRoles,
    pub(crate) append: Site,
    pub(crate) increment: Site,
    pub(crate) advance: Site,
    pub(crate) terminal_move: Site,
    pub(crate) read_active: Site,
    pub(crate) read_total: Site,
    /// A separate source read after the loop, in final product field order.
    pub(crate) tail_selector: FieldRead,
    pub(crate) result: Site,
    pub(crate) cases: Vec<SelectorCase>,
    pub(crate) drop_moved: Site,
    pub(crate) drop_output: Site,
}

#[derive(Debug)]
pub(crate) struct CloneRoles {
    pub(crate) declaration: l::Id,
    pub(crate) fields: [FieldRead; 3],
    pub(crate) title_view: Site,
    pub(crate) title_copy: Site,
    pub(crate) construct: Site,
    pub(crate) drop_moved: Site,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SelectorCase {
    pub(crate) tag: u32,
    pub(crate) branch: usize,
    pub(crate) action: SelectorAction,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SelectorAction {
    Constant(bool),
    ReadDone(Site),
    NegateDone { read: Site, negate: Site },
}

pub(crate) fn check(
    source: &l::Source,
    declaration: &l::Declaration,
    vectors: &Intrinsics,
    text: &owned_text::Intrinsics,
    enums: &mut Enums,
) -> Result<Conditional> {
    require(declaration.item_meta.opacity == "Transparent")?;
    let cx = Source::check_parameter(source, declaration, vectors, text)?;
    let body = &declaration.body["Structured"]["body"];
    let root = activity(body)?;
    let [
        new,
        zero,
        zero_active,
        loop_,
        move_vec,
        read_active,
        read_total,
        read_selector,
        finish,
        drop_moved,
        drop_vec,
        return_,
    ] = root.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let output = &kind(*new)["Call"]["dest"];
    let element = cx.vector_element(&output["ty"])?;
    require(vectors.matches_new_call(&call(*new)?)?)?;
    let counter = zero_u32(*zero)?;
    let active = zero_u32(*zero_active)?;

    let loop_body = &kind(*loop_)["Loop"];
    let steps = activity(loop_body)?;
    let [
        guard_copy,
        guard_cast,
        length_loan,
        length,
        compare,
        guard,
        index_loan,
        index_copy,
        index_cast,
        index,
        item_loan,
        completion,
        update_active,
        mention,
        select,
        read_show,
        conditional_append,
        increment,
        advance,
        backedge,
    ] = steps.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let length_place = &cx.borrow(*length_loan, "Shared")?["place"];
    let input = field_of(length_place, 1)?;
    let length_result = cx.method(*length, &[assign(*length_loan)?.0])?;
    let guard_index = cast_counter(*guard_copy, *guard_cast, local(counter)?)?;
    let (condition, comparison) = assign(*compare)?;
    require(
        vectors.validate_len_call(&call(*length)?)?
            && condition["ty"] == bool_type()
            && *comparison
                == json!({"BinaryOp":["Lt", as_move(guard_index), as_move(length_result)]}),
    )?;
    let (continues, breaks) = bool_switch(*guard, condition)?;
    require(
        array(&continues["statements"])?.is_empty()
            && matches!(array(&breaks["statements"])?, [row] if row["kind"] == json!({"Break":0})),
    )?;

    let indexed_arg = assign(*index_loan)?.0;
    let actual_index = cast_counter(*index_copy, *index_cast, local(counter)?)?;
    let item = cx.method(*index, &[indexed_arg, actual_index])?;
    let row = assign(*item_loan)?.0;
    let item_place = &cx.borrow(*item_loan, "Shared")?["place"];
    require(
        cx.borrow(*index_loan, "Shared")?["place"] == *length_place
            && cx.vector_element(&length_place["ty"])? == element
            && vectors.validate_wire_index(&call(*index)?)?
            && deref_of(item_place, local(item)?)
            && item_place["ty"] == element,
    )?;

    let (tested, flag, _) = copy(*completion)?;
    let done_field = field_of(flag, local(row)?)?;
    require(tested["ty"] == bool_type())?;
    let (skip_active, bump_active) = bool_switch(*update_active, tested)?;
    let [active_add, active_write] = activity(bump_active)?.try_into().map_err(|_| SHAPE)?;
    require(array(&skip_active["statements"])?.is_empty())?;
    let active_scratch = checked_increment(active_add, active_write, active)?;

    let selector = &kind(*mention)["PlaceMention"];
    let filter_field = field_of(selector, 1)?;
    require(filter_field != input)?;
    let (enum_return, copied_selector, copy_witness) = copy(*read_selector)?;
    let selector_type = parsed_type(&selector["ty"])?;
    let l::Type::Adt(adt) = selector_type.get() else {
        return Err(FLOW.into());
    };
    require(
        copied_selector == selector
            && enums.require_copy_operand(selector_type.get(), copy_witness)? == adt.id,
    )?;
    let (selection, show, _) = copy(*read_show)?;
    require(selection["ty"] == bool_type())?;
    let cases = check_selector(*select, selector, flag, show, adt, enums)?;

    let (when_selected, reject_row) = bool_switch(*conditional_append, selection)?;
    require(array(&reject_row["statements"])?.is_empty())?;
    let [reserve, clone_loan, clone_call, append] =
        activity(when_selected)?.try_into().map_err(|_| SHAPE)?;
    let reservation = cx.borrow(reserve, "TwoPhaseMut")?;
    require(reservation["place"] == *output)?;
    let clone_input = assign(clone_loan)?.0;
    let clone_place = &cx.borrow(clone_loan, "Shared")?["place"];
    require(deref_of(clone_place, local(row)?) && clone_place["ty"] == element)?;
    let cloned = cx.method(clone_call, &[clone_input])?;
    let clone = check_clone(&cx, clone_call, cloned, &element)?;
    let task = nominal(&element)?;
    let output_loan = assign(reserve)?.0;
    cx.method(append, &[output_loan, cloned])?;
    let push = call(append)?;
    require(vectors.validate_push_call(&push)?)?;
    push_intrinsic::check_borrow(
        &serde_json::from_value(reservation.clone()).map_err(|_| FLOW)?,
        push.dest.ty.get(),
    )?;
    let counter_scratch = checked_increment(*increment, *advance, counter)?;
    require(kind(*backedge) == &json!({"Continue":0}))?;

    let (returned_active, current_active, _) = copy(*read_active)?;
    let (returned_total, current_total, _) = copy(*read_total)?;
    let (returned_vec, original_vec) = move_to(*move_vec)?;
    require(
        original_vec == local(output)?
            && current_active == active
            && current_total == counter
            && local(cx.product(
                *finish,
                &[
                    assign(*move_vec)?.0,
                    returned_active,
                    returned_total,
                    enum_return,
                ],
            )?)? == 0
            && kind(*return_) == "Return",
    )?;

    let original = [
        output,
        counter,
        active,
        assign(*guard_copy)?.0,
        guard_index,
        assign(*length_loan)?.0,
        length_result,
        condition,
        indexed_arg,
        assign(*index_copy)?.0,
        actual_index,
        item,
        row,
        tested,
        active_scratch,
        show,
        selection,
        output_loan,
        clone_input,
        cloned,
        &kind(append)["Call"]["dest"],
        counter_scratch,
        assign(*move_vec)?.0,
        returned_active,
        returned_total,
        enum_return,
    ];
    let slots = original
        .into_iter()
        .map(local)
        .collect::<Result<BTreeSet<_>>>()?;
    require(slots.len() == original.len() && !slots.contains(&0) && !slots.contains(&1))?;

    let output = local(output)?;
    let element = local(cloned)?;
    let ends = [local(counter_scratch)?, local(active_scratch)?, 1];
    let drops = Drops::conditional(&cx, output, element, &ends)?;
    drops.edge(*new, &[])?;
    for row in [*length, *index, clone_call] {
        drops.edge(row, &[output])?;
    }
    drops.edge(append, &[element, output])?;
    drops.normal(*drop_moved, returned_vec, &[output])?;
    drops.normal(*drop_vec, output, &[])?;

    cx.lifetimes(body, loop_.0, guard.0, true)?;
    Ok(Conditional {
        pointer_width: source.translated.pointer_width()?,
        input: (1, input),
        model: nominal(cx.reference(cx.locals[&1], "Shared")?.1)?,
        task,
        output_type: nominal(cx.locals[&0])?,
        filter_type: adt.id,
        output,
        counter: local(counter)?,
        active: local(active)?,
        traversal: site(*loop_)?,
        initializer: site(*new)?,
        guard_copy: site(*guard_copy)?,
        guard_cast: site(*guard_cast)?,
        comparison: site(*compare)?,
        guard: site(*guard)?,
        length_loan: site(*length_loan)?,
        length: site(*length)?,
        index_loan: site(*index_loan)?,
        index_copy: site(*index_copy)?,
        index_cast: site(*index_cast)?,
        index: site(*index)?,
        element_loan: site(*item_loan)?,
        completion: FieldRead {
            site: site(*completion)?,
            field: done_field,
        },
        active_switch: site(*update_active)?,
        active_increment: site(active_add)?,
        active_advance: site(active_write)?,
        enum_mention: site(*mention)?,
        enum_switch: site(*select)?,
        read_show: site(*read_show)?,
        selection_switch: site(*conditional_append)?,
        reservation: site(reserve)?,
        clone_loan: site(clone_loan)?,
        clone_call: site(clone_call)?,
        clone,
        append: site(append)?,
        increment: site(*increment)?,
        advance: site(*advance)?,
        terminal_move: site(*move_vec)?,
        read_active: site(*read_active)?,
        read_total: site(*read_total)?,
        tail_selector: FieldRead {
            site: site(*read_selector)?,
            field: filter_field,
        },
        result: site(*finish)?,
        cases,
        drop_moved: site(*drop_moved)?,
        drop_output: site(*drop_vec)?,
    })
}

fn bool_type() -> Value {
    json!({"Untagged":{"Scalar":"Bool"}})
}

fn bool_switch<'a>(row: Row<'a>, test: &Value) -> Result<(&'a Value, &'a Value)> {
    let switch = &kind(row)["Switch"];
    let [yes, no] = array(&switch["branches"])? else {
        return Err(SHAPE.into());
    };
    require(
        test["ty"] == bool_type()
            && switch["data"]
                == json!({
                    "scrutinee":{"Value":as_move(test)},
                    "branches":[[{"Untagged":{"kind":{"Bool":false},"ty":bool_type()}},1]],
                    "fallback":0
                }),
    )?;
    Ok((yes, no))
}

fn copy(row: Row<'_>) -> Result<(&Value, &Value, &Value)> {
    let (dest, value) = assign(row)?;
    let [source, trait_ref] = array(&operand(value, "Use")?["Copy"])? else {
        return Err(FLOW.into());
    };
    require(dest["ty"] == source["ty"])?;
    Ok((dest, source, trait_ref))
}

fn zero_u32(row: Row<'_>) -> Result<&Value> {
    let (place, value) = assign(row)?;
    require(u32_type(&place["ty"]) && constant(operand(value, "Use")?, "0"))?;
    Ok(place)
}

fn checked_increment<'a>(add: Row<'a>, write: Row<'a>, counter: &Value) -> Result<&'a Value> {
    let (scratch, operation) = assign(add)?;
    let [op, read, one] = array(&operation["BinaryOp"])? else {
        return Err(FLOW.into());
    };
    let [source, _] = array(&read["Copy"])? else {
        return Err(FLOW.into());
    };
    require(
        u32_type(&scratch["ty"])
            && *op == json!({"Add":"Panic"})
            && source == counter
            && constant(one, "1")
            && move_to(write)? == (local(counter)?, local(scratch)?),
    )?;
    Ok(scratch)
}

fn check_selector(
    row: Row<'_>,
    selector: &Value,
    flag: &Value,
    show: &Value,
    adt: &l::Adt,
    enums: &mut Enums,
) -> Result<Vec<SelectorCase>> {
    let switch = &kind(row)["Switch"];
    let data = &switch["data"];
    let branches = array(&switch["branches"])?;
    let criteria = array(&data["branches"])?;
    require(
        data["scrutinee"] == json!({"Discriminant":selector})
            && data["fallback"].is_null()
            && data.as_object().is_some_and(|d| d.len() == 3)
            && branches.len() == criteria.len()
            && enums.select(adt)?,
    )?;
    let enum_id = enums.layout(adt)?.ok_or(FLOW)?;
    let known = &enums.layouts[enum_id.0].discriminants;
    let mut seen_tags = BTreeSet::new();
    let mut seen_branches = BTreeSet::new();
    let mut cases = Vec::new();
    for criterion in criteria {
        let [constant, branch] = array(criterion)? else {
            return Err(FLOW.into());
        };
        let constant = &constant["Untagged"];
        let [tagged, variant] = array(&constant["kind"]["Discriminant"])? else {
            return Err(FLOW.into());
        };
        let tag = enums.constructor_tag(adt, id(variant)?)?;
        require(
            u32_type(&constant["ty"])
                && *tagged == selector["ty"]["Untagged"]["Adt"]
                && seen_tags.insert(tag)
                && seen_branches.insert(id(branch)?),
        )?;
        let branch_index = id(branch)?;
        let branch = branches.get(branch_index).ok_or(FLOW)?;
        let steps = activity(branch)?;
        let action = match steps.as_slice() {
            [step] => {
                let (dest, rhs) = assign(*step)?;
                let value = operand(rhs, "Use")?;
                require(dest == show)?;
                if copy(*step).is_ok_and(|(_, src, _)| src == flag) {
                    SelectorAction::ReadDone(site(*step)?)
                } else {
                    let constant = &value["Const"]["Untagged"];
                    let truth = constant["kind"]["Bool"].as_bool().ok_or(FLOW)?;
                    require(
                        *value
                            == json!({"Const":{"Untagged":{"kind":{"Bool":truth},"ty":bool_type()}}}),
                    )?;
                    SelectorAction::Constant(truth)
                }
            }
            [read, negate] => {
                let (scratch, flag_source, _) = copy(*read)?;
                let (dest, rhs) = assign(*negate)?;
                require(
                    flag_source == flag
                        && scratch != show
                        && local(scratch)? > 1
                        && dest == show
                        && *rhs == json!({"UnaryOp":["Not", as_move(scratch)]}),
                )?;
                let [live, _, _, dead] = array(&branch["statements"])? else {
                    return Err(FLOW.into());
                };
                require(
                    live["kind"] == json!({"StorageLive":local(scratch)?})
                        && dead["kind"] == json!({"StorageDead":local(scratch)?}),
                )?;
                SelectorAction::NegateDone {
                    read: site(*read)?,
                    negate: site(*negate)?,
                }
            }
            _ => return Err(FLOW.into()),
        };
        cases.push(SelectorCase {
            tag,
            branch: branch_index,
            action,
        });
    }
    require(seen_tags.len() == known.len() && known.iter().all(|tag| seen_tags.contains(tag)))?;
    Ok(cases)
}

// Accept one exact readonly record projection and standard text clone.
// The call's body is checked independently of its name or extraction ID.
fn check_clone(
    cx: &Source<'_>,
    row: Row<'_>,
    cloned: &Value,
    element: &Value,
) -> Result<CloneRoles> {
    let call = &kind(row)["Call"]["call"];
    let function = &call["func"]["Regular"];
    let target = id(&function["kind"]["Fun"])?;
    let mut matching = cx
        .crate_
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|declaration| declaration.def_id == target);
    let declaration = matching.next().ok_or(FLOW)?;
    require(
        matching.next().is_none()
            && declaration.item_meta.opacity == "Transparent"
            && cloned["ty"] == *element
            && call["safety"] == "Inherit"
            && *function
                == json!({"kind":{"Fun":target},"generics":{
                    "regions":function["generics"]["regions"],"types":[],"const_generics":[],"trait_refs":[]
                }}),
    )?;
    let clone = Source::check_parameter(cx.crate_, declaration, cx.vectors, cx.text)?;
    let (_, borrowed_type) = clone.reference(clone.locals[&1], "Shared")?;
    require(borrowed_type == element && clone.locals[&0] == element)?;
    let body = &declaration.body["Structured"]["body"];
    let steps = activity(body)?;
    let [
        read_number,
        read_flag,
        input_loan,
        as_str,
        from_str,
        create,
        drop,
        ret,
    ] = steps.as_slice()
    else {
        return Err(SHAPE.into());
    };
    let (number, number_field, _) = copy(*read_number)?;
    let (flag, flag_field, _) = copy(*read_flag)?;
    let input = &clone.borrow(*input_loan, "Shared")?["place"];
    let view = clone.method(*as_str, &[assign(*input_loan)?.0])?;
    let text = clone.method(*from_str, &[view])?;
    require(
        u32_type(&number["ty"])
            && flag["ty"] == bool_type()
            && field_of(number_field, 1)? == 0
            && field_of(flag_field, 1)? == 1
            && field_of(input, 1)? == 2
            && clone.text.is_string(parsed_type(&input["ty"])?.get())
            && text["ty"] == input["ty"]
            && clone
                .text
                .validate_as_str_call(&super::call(*as_str)?, true)?
            && clone
                .text
                .validate_from_str_call(&super::call(*from_str)?, true)?
            && local(clone.product(*create, &[number, flag, text])?)? == 0
            && kind(*ret) == "Return",
    )?;
    let slots = [number, flag, assign(*input_loan)?.0, view, text]
        .into_iter()
        .map(local)
        .collect::<Result<BTreeSet<_>>>()?;
    require(slots.len() == 5 && !slots.contains(&0) && !slots.contains(&1))?;
    let drop_tail = |edge: &Value| -> Result<()> {
        require(matches!(array(&edge["statements"])?, [param, end]
            if param["kind"] == json!({"StorageDead":1}) && end["kind"] == "UnwindResume"))
    };
    for step in [as_str, from_str] {
        drop_tail(&kind(*step)["Call"]["on_unwind"])?;
    }
    let drop_site = site(*drop)?;
    let drop = &kind(*drop)["Drop"];
    let metadata = &drop["fn_ptr"];
    let [region] = array(&metadata["generics"]["regions"])? else {
        return Err(CLEANUP.into());
    };
    require(
        drop["place"] == *text
            && drop["kind"] == "Conditional"
            && clone.body_region(region)
            && *metadata
                == json!({"kind":{"Fun":clone.text.standard_destructor(clone.crate_)?},
            "generics":{"regions":[region],"types":[],"const_generics":[],"trait_refs":[]}}),
    )?;
    drop_tail(&drop["on_unwind"])?;
    let mut live = BTreeSet::from([1]);
    clone.lifetime_segment(array(&body["statements"])?, &mut live, true)?;
    require(live == BTreeSet::from([0]))?;
    Ok(CloneRoles {
        declaration: target,
        fields: [
            FieldRead {
                site: site(*read_number)?,
                field: 0,
            },
            FieldRead {
                site: site(*read_flag)?,
                field: 1,
            },
            FieldRead {
                site: site(*input_loan)?,
                field: 2,
            },
        ],
        title_view: site(*as_str)?,
        title_copy: site(*from_str)?,
        construct: site(*create)?,
        drop_moved: drop_site,
    })
}

#[cfg(test)]
mod tests;
