//! Recognize the role of a two-argument optional-handle producer.
//! A fallible method and the local Result-to-Option caller are still two
//! ordinary functions. This witness never replaces their code with a host.
use super::*;
use l::{Operand as O, PlaceKind as P, Rvalue as R, StatementKind as S};

const ERROR: &str = "optional selector requires its checked receiver, result conversion and caller";

pub(crate) struct Producer {
    pub(crate) receiver: l::Id,
    pub(crate) element: l::Id,
    pub(crate) host: l::Id,
    pub(crate) helper: l::Id,
}

pub(crate) fn producer(records: &RecordContext<'_>, id: l::Id) -> Option<Producer> {
    if let Some(leaf) = records.readonly_host_leaves.get(&id) {
        let Output::OptionalRecord { record, .. } = leaf.result else {
            return None;
        };
        if !matches!(
            leaf.arguments.as_slice(),
            [Input::ReceiverField(_), Input::Argument(1)]
        ) {
            return None;
        }
        return Some(Producer {
            receiver: leaf.receiver,
            element: record,
            host: leaf.host,
            helper: leaf.helper()?,
        });
    }
    let source = records.result_drop_source?;
    let caller = declaration(source, id).ok()?;
    checked(source, caller, records).ok()
}

fn declaration(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    source
        .translated
        .fun_decls
        .get(id)
        .and_then(Option::as_ref)
        .filter(|d| d.def_id == id)
        .ok_or(ERROR.into())
}
fn local(place: &l::Place) -> Result<l::Id> {
    if let P::Local(id) = place.kind {
        Ok(id)
    } else {
        Err(ERROR.into())
    }
}

fn receiver(d: &l::Declaration) -> Result<l::Id> {
    check_binders(d, 2)?;
    let signature = signature(d)?;
    let [first, second] = signature.inputs.as_slice() else {
        return Err(ERROR.into());
    };
    let Type::Shared(Base::Record(owner), Region::Free(0)) = shape(first.get())? else {
        return Err(ERROR.into());
    };
    if !matches!(
        shape(second.get())?,
        Type::Shared(Base::Str(_), Region::Free(1))
    ) || !d.item_meta.is_local
        || d.item_meta.is_extern
    {
        return Err(ERROR.into());
    }
    Ok(owner)
}

fn body(d: &l::Declaration) -> Result<l::StructuredBody> {
    let l::Body::Structured(body) = serde_json::from_value(d.body.clone()).map_err(|_| ERROR)?
    else {
        return Err(ERROR.into());
    };
    Ok(body)
}

// optional_drops checks each release and its termination metadata. Also
// require the exact outstanding owners on every reachable unwind.
fn cleanup(block: &l::Block, owners: &[l::Id]) -> Result<()> {
    let (drops, tail) = block
        .statements
        .split_at_checked(owners.len())
        .ok_or(ERROR)?;
    if !argument_tail(tail, 2, true)
        || !drops
            .iter()
            .zip(owners)
            .all(|(s, id)| matches!(&s.kind,S::Drop{place,..} if local(place)==Ok(*id)))
    {
        return Err(ERROR.into());
    }
    Ok(())
}

fn release(s: &l::Statement, owner: l::Id, pending: &[l::Id]) -> Result<()> {
    let S::Drop {
        place, on_unwind, ..
    } = &s.kind
    else {
        return Err(ERROR.into());
    };
    if local(place)? != owner {
        return Err(ERROR.into());
    }
    let block = serde_json::from_value(on_unwind.clone()).map_err(|_| ERROR)?;
    cleanup(&block, pending)
}

fn split(body: &l::StructuredBody) -> Result<(&l::CallStatement, &l::Block, &l::Block)> {
    let steps = &body.body.statements;
    if steps.len() != 15 || body.locals.arg_count != 2 {
        return Err(ERROR.into());
    }
    let (S::Call(call), S::Switch(choice)) = (&steps[6].kind, &steps[9].kind) else {
        return Err(ERROR.into());
    };
    let l::Scrutinee::Discriminant(subject) = &choice.data.scrutinee else {
        return Err(ERROR.into());
    };
    let l::Type::Adt(result) = subject.ty.get() else {
        return Err(ERROR.into());
    };
    if local(subject)? != local(&call.dest)?
        || !matches!(call.dest.ty.get(),l::Type::Adt(ty)if ty==result)
    {
        return Err(ERROR.into());
    }
    cleanup(&call.on_unwind, &[])?;
    release(&steps[10], local(subject)?, &[])?;
    if !matches!(steps[11].kind,S::StorageDead(id) if local(subject)==Ok(id))
        || !argument_tail(&steps[12..], 2, false)
    {
        return Err(ERROR.into());
    }
    let (ok, err) = crate::scalar_core::optional_records::optional_arms(choice, result)?;
    if (ok, err) != (0, 1) {
        return Err(ERROR.into());
    }
    Ok((call, &choice.branches[ok], &choice.branches[err]))
}

fn target(call: &l::CallStatement) -> l::Id {
    let l::Function::Regular(ref f) = call.call.func;
    let l::FunctionKind::Fun(id) = f.kind;
    id
}

fn arguments(body: &l::StructuredBody, call: &l::CallStatement, project: bool) -> Result<()> {
    let steps = &body.body.statements;
    let [O::Move(first), O::Move(second)] = call.call.args.as_slice() else {
        return Err(ERROR.into());
    };
    let S::Assign(a, source) = &steps[3].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(b, R::Ref(text)) = &steps[5].kind else {
        return Err(ERROR.into());
    };
    if local(a)? != local(first)?
        || local(b)? != local(second)?
        || local(promoted_str::reborrow(text)?)? != 2
    {
        return Err(ERROR.into());
    }
    let receiver = match (project, source) {
        (false, R::Ref(borrow)) if matches!(borrow.kind, l::BorrowKind::Shared) => &borrow.place,
        (true, R::Use(O::Copy(field, _), _)) => {
            let P::Projection(base, l::Projection::Field(None, 0)) = &field.kind else {
                return Err(ERROR.into());
            };
            base.as_ref()
        }
        _ => return Err(ERROR.into()),
    };
    if !matches!(&receiver.kind, P::Projection(base,l::Projection::Deref) if matches!(base.kind,P::Local(1)))
    {
        return Err(ERROR.into());
    }
    Ok(())
}

fn payload(field: &l::Place, result: &l::Place, tag: usize) -> bool {
    matches!(&field.kind, P::Projection(base,l::Projection::Field(Some(t),0))
        if *t==tag && local(base).is_ok_and(|id|local(result)==Ok(id)))
}

fn mapped_arms(
    d: &l::Declaration,
    call: &l::CallStatement,
    ok: &l::Block,
    err: &l::Block,
    output: &l::Adt,
    convert: &l::CallStatement,
    copy: &Value,
) -> Result<()> {
    let S::Assign(word, R::Use(O::Copy(ok_field, _), _)) = &ok.statements[1].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(raw, R::Use(O::Copy(input, _), _)) = &ok.statements[4].kind else {
        return Err(ERROR.into());
    };
    let [O::Move(argument)] = convert.call.args.as_slice() else {
        return Err(ERROR.into());
    };
    let S::Assign(error, R::Use(O::Move(err_field), _)) = &err.statements[1].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(forwarded, R::Use(O::Move(from), _)) = &err.statements[3].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(dest, R::Aggregate(l::Aggregate::Adt(ty, Some(1), None), args)) =
        &err.statements[4].kind
    else {
        return Err(ERROR.into());
    };
    let [O::Move(to)] = args.as_slice() else {
        return Err(ERROR.into());
    };
    let pending = local(&call.dest)?;
    cleanup(&convert.on_unwind, &[pending])?;
    release(
        &err.statements[5],
        local(forwarded)?,
        &[local(error)?, pending],
    )?;
    release(&err.statements[7], local(error)?, &[pending])?;
    let root = &d.body["Structured"]["body"]["statements"];
    let mapped = &root[9]["kind"]["Switch"]["branches"][0]["statements"];
    if !payload(ok_field, &call.dest, 0)
        || !payload(err_field, &call.dest, 1)
        || local(raw)? != local(argument)?
        || local(word)? != local(input)?
        || local(error)? != local(from)?
        || local(forwarded)? != local(to)?
        || local(dest)? != 0
        || ty != output
        || [&root[3], &mapped[1], &mapped[4]]
            .into_iter()
            .any(|s| &s["kind"]["Assign"][1]["Use"][0]["Copy"][1] != copy)
    {
        return Err(ERROR.into());
    }
    Ok(())
}

pub(crate) fn method(
    source: &l::Source,
    d: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Producer> {
    let owner = receiver(d)?;
    if d.src != json!({"InherentImpl":{"self_ty":d.signature["inputs"][0]["Untagged"]["Ref"][1]}})
        || closed_scalar_product(source, owner)? != 1
    {
        return Err(ERROR.into());
    }
    let signature = signature(d)?;
    let l::Type::Adt(output) = signature.output.get() else {
        return Err(ERROR.into());
    };
    let [success, error] = records.result_payloads(output)?.ok_or(ERROR)?;
    let l::Type::Adt(option) = success.get() else {
        return Err(ERROR.into());
    };
    let item = records.optional_payload(option)?.ok_or(ERROR)?;
    let Type::Value(Base::Record(element)) = shape(item.get())? else {
        return Err(ERROR.into());
    };
    if closed_scalar_product(source, element)? != 1 {
        return Err(ERROR.into());
    }
    let typed = body(d)?;
    let (call, ok, err) = split(&typed)?;
    arguments(&typed, call, true)?;
    let host = host_calls::target(call, records)?.ok_or(ERROR)?;
    let l::Type::Adt(raw) = call.dest.ty.get() else {
        return Err(ERROR.into());
    };
    let [word, failed] = records.result_payloads(raw)?.ok_or(ERROR)?;
    if shape(word.get())? != U32
        || !matches!((failed.get(),error.get()),(l::Type::Adt(a),l::Type::Adt(b)) if a==b)
        || ok.statements.len() != 10
        || err.statements.len() != 9
    {
        return Err(ERROR.into());
    }
    let S::Call(convert) = &ok.statements[5].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(output_place, R::Aggregate(l::Aggregate::Adt(ty, Some(0), None), args)) =
        &ok.statements[7].kind
    else {
        return Err(ERROR.into());
    };
    let [O::Move(value)] = args.as_slice() else {
        return Err(ERROR.into());
    };
    if local(output_place)? != 0 || ty != output || local(value)? != local(&convert.dest)? {
        return Err(ERROR.into());
    }
    let proof = copy_u32(source)?;
    mapped_arms(d, call, ok, err, output, convert, &proof)?;
    optional_result::check_constructor(source, target(convert), option, &proof)?;
    Ok(Producer {
        receiver: owner,
        element,
        host,
        helper: target(convert),
    })
}

pub(crate) fn checked(
    source: &l::Source,
    d: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Producer> {
    if d.src != "Normal" || d.item_meta.attr_info.public {
        return Err(ERROR.into());
    }
    let owner = receiver(d)?;
    let typed = body(d)?;
    let (call, ok, err) = split(&typed)?;
    arguments(&typed, call, false)?;
    let selected = declaration(source, target(call))?;
    if d.signature["inputs"] != selected.signature["inputs"]
        || d.signature["output"]
            != selected.signature["output"]["Untagged"]["Adt"]["generics"]["types"][0]
        || ok.statements.len() != 4
        || err.statements.len() != 1
    {
        return Err(ERROR.into());
    }
    let S::Assign(dest, R::Aggregate(l::Aggregate::Adt(ty, Some(0), None), args)) =
        &err.statements[0].kind
    else {
        return Err(ERROR.into());
    };
    if local(dest)? != 0 || !args.is_empty() || !records.is_optional(ty) {
        return Err(ERROR.into());
    }
    let S::Assign(payload, R::Use(O::Move(field), _)) = &ok.statements[1].kind else {
        return Err(ERROR.into());
    };
    let S::Assign(returned, R::Use(O::Move(input), _)) = &ok.statements[2].kind else {
        return Err(ERROR.into());
    };
    if local(returned)? != 0
        || local(input)? != local(payload)?
        || !matches!(&field.kind,P::Projection(base,l::Projection::Field(Some(0),0)) if local(base)==local(&call.dest))
    {
        return Err(ERROR.into());
    }
    let found = method(source, selected, records)?;
    if found.receiver != owner {
        return Err(ERROR.into());
    }
    Ok(found)
}
