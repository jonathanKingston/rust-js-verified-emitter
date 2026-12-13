//! A fresh local String from a checked value call is moved via one
//! temporary into the returned product. The ordinary ownership walk
//! validates both conditional drops, the inner cleanup and every move.
use super::{RecordContext, Result, l};
use crate::scalar_core::wire_drop::Releases;
use l::StatementKind as S;
const BAD: &str = "returned text requires one local String transfer into its field";

pub(super) fn check(body: &l::StructuredBody, records: &RecordContext<'_>) -> Result<bool> {
    let Some(ret) = body.locals.locals.iter().find(|l| l.index == 0) else {
        return Err(BAD.into());
    };
    if records.owned_text.is_string(ret.ty.get()) {
        return Ok(false);
    }
    let l::Type::Adt(product) = ret.ty.get() else {
        return Err(BAD.into());
    };
    Releases::returned_text_field(records.pattern_source.ok_or(BAD)?, records, product)?;
    let [
        start,
        live,
        call,
        read,
        temp,
        transfer,
        result,
        release,
        dead,
        outer,
        end,
        exit,
    ] = body.body.statements.as_slice()
    else {
        return Err(BAD.into());
    };
    let (
        S::StorageLive(owner),
        S::Call(make),
        S::Borrowck(l::Borrowck::FakeRead(first)),
        S::StorageLive(slot),
    ) = (&live.kind, &call.kind, &read.kind, &temp.kind)
    else {
        return Err(BAD.into());
    };
    let S::Assign(dest, l::Rvalue::Use(l::Operand::Move(from), mode)) = &transfer.kind else {
        return Err(BAD.into());
    };
    let S::Assign(output, l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), args)) =
        &result.kind
    else {
        return Err(BAD.into());
    };
    let [l::Operand::Move(item)] = args.as_slice() else {
        return Err(BAD.into());
    };
    let (
        S::Drop {
            place: inner_place,
            on_unwind: inner_unwind,
            ..
        },
        S::Drop {
            place: outer_place,
            on_unwind: outer_unwind,
            ..
        },
    ) = (&release.kind, &outer.kind)
    else {
        return Err(BAD.into());
    };
    let string = |p: &l::Place, id: l::Id| {
        matches!(p.kind,l::PlaceKind::Local(i) if i==id) && records.owned_text.is_string(p.ty.get())
    };
    if body.locals.arg_count != 0
        || body.locals.locals.len() != 3
        || owner == slot
        || *slot == 0
        || *owner == 0
        || ![owner, slot].iter().all(|id| {
            body.locals
                .locals
                .iter()
                .any(|l| l.index == **id && records.owned_text.is_string(l.ty.get()))
        })
        || !matches!(start.kind, S::StorageLive(0))
        || !matches!(exit.kind, S::Return)
        || !make.call.args.is_empty()
        || !matches!(make.on_unwind.statements.as_slice(),[s] if matches!(s.kind,S::UnwindResume))
        || ![&make.dest, first, from, outer_place]
            .into_iter()
            .all(|p| string(p, *owner))
        || ![dest, item, inner_place]
            .into_iter()
            .all(|p| string(p, *slot))
        || mode != "Yes"
        || !matches!(output.kind, l::PlaceKind::Local(0))
        || adt != product
        || !matches!(output.ty.get(),l::Type::Adt(a) if a==product)
        || !matches!(dead.kind,S::StorageDead(id) if id==*slot)
        || !matches!(end.kind,S::StorageDead(id) if id==*owner)
        || inner_unwind["statements"].as_array().map(Vec::len) != Some(2)
        || inner_unwind["statements"][0]["kind"]["Drop"]["on_unwind"]["statements"]
            .as_array()
            .map(Vec::len)
            != Some(1)
        || outer_unwind["statements"].as_array().map(Vec::len) != Some(1)
    {
        return Err(BAD.into());
    }
    Ok(true)
}
