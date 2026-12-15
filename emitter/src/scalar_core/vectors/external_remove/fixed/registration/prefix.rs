//! State construction and calls that run before the first attachment.
//! Store the actual operands and helper identities for subsequent linking.
use super::*;

#[derive(Debug)]
pub(crate) struct Initial {
    pub(crate) create: Id,
    pub(crate) update: Id,
    pub(crate) install: Id,
    pub(crate) observe: Id,
    pub(crate) flag: bool,
    pub(crate) selector: String,
    pub(crate) lookup: Id,
    pub(crate) method: Id,
    pub(crate) consume: Id,
}

pub(super) fn check<'s>(
    f: &mut Frame<'s>,
    source: &'s l::Source,
    records: &RecordContext<'s>,
    state: Id,
    model: &'s Value,
    optional: &Value,
    vector: &Value,
) -> Result<(Initial, &'s Value, &'s Value)> {
    let owner = f.ty(0)?;
    require(f.ty(state)? == owner, SHAPE)?;
    let data = f.live()?;
    require(f.ty(data)? == model, SHAPE)?;
    let create = f.call(data, &[], 0, &[], None)?;
    ordinary(source, create, &[], model)?;
    f.own(source, records, data)?;
    let absent = f.live()?;
    let typed: l::Untagged<l::Type> =
        serde_json::from_value(optional.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(option) = typed.get() else {
        return Err(SHAPE.into());
    };
    require(
        f.ty(absent)? == optional
            && records.optional_payload(option)?.is_some_and(|item| {
                crate::scalar_core::ty(item.get()) == Ok(c::Type::UInt(c::UInt::U32))
            }),
        SHAPE,
    )?;
    assign(
        f,
        absent,
        json!({"Aggregate":[{"Adt":[optional["Untagged"]["Adt"],0,null]},[]]}),
    )?;
    let empty = f.live()?;
    let element = &vector["Untagged"]["Adt"]["generics"]["types"][0];
    let call: l::CallStatement =
        serde_json::from_value(f.peek()?["Call"].clone()).map_err(|_| SHAPE)?;
    require(
        f.ty(empty)? == vector && records.vectors.matches_new_call(&call)?,
        SHAPE,
    )?;
    f.call(empty, &[], 0, &[element], None)?;
    let fields = [f.moved(data)?, f.moved(absent)?, f.moved(empty)?];
    assign(
        f,
        state,
        json!({"Aggregate":[{"Adt":[owner["Untagged"]["Adt"],null,null]},fields]}),
    )?;
    f.drop_moved_vector(empty, records)?;
    f.dead(&[empty, absent])?;
    f.release_moved(data)?;
    f.dead(&[data])?;
    f.mention(state)?;
    f.own(source, records, state)?;

    let effect = f.live()?;
    let unit = f.ty(effect)?;
    require(canonical_unit(source, unit), SHAPE)?;
    let loan = f.live()?;
    let base = f.live()?;
    let field = same_path(f.place(state)?, json!({"Field":[null,0]}), model);
    f.borrow(base, field, "Mut", unit)?;
    f.borrow(loan, f.deref(base)?, "TwoPhaseMut", unit)?;
    let update = f.call(effect, &[f.moved(loan)?], 1, &[], None)?;
    ordinary(source, update, &[&mutable(model)], unit)?;
    f.dead(&[loan, base, effect])?;
    let effect = f.live()?;
    require(f.ty(effect)? == unit, SHAPE)?;
    let install = f.call(effect, &[], 0, &[], None)?;
    ordinary(source, install, &[], unit)?;
    f.dead(&[effect])?;

    let effect = f.live()?;
    let read = f.live()?;
    let held = f.live()?;
    f.borrow(held, f.place(state)?, "Shared", unit)?;
    f.borrow(read, f.deref(held)?, "Shared", unit)?;
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let flag = f.peek()?["Call"]["call"]["args"][1]["Const"]["Untagged"]["kind"]["Bool"]
        .as_bool()
        .ok_or(SHAPE)?;
    let constant = json!({"Const":{"Untagged":{"kind":{"Bool":flag},"ty":boolean}}});
    require(f.ty(effect)? == unit, SHAPE)?;
    let observe = f.call(effect, &[f.moved(read)?, constant], 1, &[], None)?;
    ordinary(source, observe, &[&shared(0, owner), &boolean], unit)?;
    f.dead(&[read, held, effect])?;

    let effect = f.live()?;
    let result = f.live()?;
    let loan = f.live()?;
    let target = f.live()?;
    let receiver = f.ty(target)?;
    let nominal = trivial(source, records, receiver)?;
    let string = &f.peek_live_type()?["Untagged"]["Ref"][1];
    let (text, held, selector) = f.text(records, string)?;
    let lookup = f.call(target, &[f.moved(text)?], 1, &[], None)?;
    ordinary(source, lookup, &[&shared(0, string)], receiver)?;
    f.borrow(loan, f.place(target)?, "Shared", unit)?;
    f.dead(&[text])?;
    let method = f.call(result, &[f.moved(loan)?], 1, &[], None)?;
    let result_ty = f.ty(result)?;
    let leaf = records.readonly_host_leaves.get(&method).ok_or(METHOD)?;
    require(
        leaf.receiver == nominal
            && leaf.result == readonly_host_leaf::Output::CheckedResult
            && declaration(source, method)?.signature
                == safe_signature(&[&shared(0, receiver)], result_ty)
            && result_ty["Untagged"]["Adt"]["generics"]["types"][0] == *unit,
        METHOD,
    )?;
    f.dead(&[loan])?;
    let consume = f.call(effect, &[f.moved(result)?], 0, &[], Some((result, records)))?;
    ordinary(source, consume, &[result_ty], unit)?;
    require(f.ty(effect)? == unit, SHAPE)?;
    f.dead(&[result, held, target, effect])?;
    Ok((
        Initial {
            create,
            update,
            install,
            observe,
            flag,
            selector,
            lookup,
            method,
            consume,
        },
        unit,
        string,
    ))
}
