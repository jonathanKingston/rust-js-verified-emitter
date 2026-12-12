//! A single new Vec<u32> returned after straight-line push calls.
//! A reservation may surround scalar calls, including authorized imports.
//! No argument can observe the owner. Check the drop on each unwind edge
//! before allowing the ordinary scalar lowering to consume that call.
use super::{
    Result,
    bounded_map::observations::Append,
    l,
    push_intrinsic::{body_region, check_borrow, same_loan, same_type},
};
use crate::scalar_core::{
    RecordContext, c, local_place_occurrences, optional_drops::check_cleanup_termination,
};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

const BAD: &str = "expected a private fresh Vec with ordered scalar appends";
const CLEANUP: &str = "fresh Vec needs its own exact release and resume";

pub(in crate::scalar_core) struct Returned<'a> {
    pub owner: l::Id,
    pub appends: Vec<Append<'a>>,
    pub calls: Vec<&'a l::CallStatement>,
}

fn local(p: &l::Place) -> Result<l::Id> {
    match p.kind {
        l::PlaceKind::Local(id) => Ok(id),
        _ => Err(BAD.into()),
    }
}

struct Owner<'a, 's> {
    id: l::Id,
    vector: &'a l::Type,
    region_count: u64,
    types: BTreeMap<l::Id, &'a l::Type>,
    records: &'a RecordContext<'s>,
}
impl Owner<'_, '_> {
    fn check(&self, p: &l::Place) -> Result<()> {
        if local(p)? != self.id || !same_type(p.ty.get(), self.vector) {
            return Err(BAD.into());
        }
        Ok(())
    }

    fn release(&self, s: &l::Statement, unwind: bool) -> Result<()> {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &s.kind
        else {
            return Err(CLEANUP.into());
        };
        self.check(place)?;
        if !self
            .records
            .vectors
            .validate_drop_metadata(place, fn_ptr, kind)?
            || body_region(&fn_ptr["generics"]["regions"][0]).is_none_or(|r| r >= self.region_count)
        {
            return Err(CLEANUP.into());
        }
        if unwind {
            let panic = self.records.vectors.panic_in_cleanup.ok_or(CLEANUP)?;
            check_cleanup_termination(on_unwind, &self.types, panic)?;
        } else {
            let resume: l::Block =
                serde_json::from_value(on_unwind.clone()).map_err(|_| CLEANUP)?;
            if !matches!(
                resume.statements.as_slice(),
                [l::Statement {
                    kind: l::StatementKind::UnwindResume
                }]
            ) {
                return Err(CLEANUP.into());
            }
        }
        Ok(())
    }
}

pub(in crate::scalar_core) fn bind<'a>(
    body: &'a l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Option<Returned<'a>>> {
    use l::StatementKind as S;
    let [
        start,
        live,
        constructor,
        read,
        middle @ ..,
        transfer,
        drop,
        dead,
        ret,
    ] = body.body.statements.as_slice()
    else {
        return Ok(None);
    };
    let (S::Call(new), S::Assign(result, l::Rvalue::Use(l::Operand::Move(source), mode))) =
        (&constructor.kind, &transfer.kind)
    else {
        return Ok(None);
    };
    if !matches!(result.kind, l::PlaceKind::Local(0))
        || !records.vectors.matches_new_call(new)?
        || records.ty(result.ty.get())? != c::Type::Vector(c::VectorElement::UInt(c::UInt::U32))
    {
        return Ok(None);
    }

    let id = local(&new.dest)?;
    let types: BTreeMap<_, _> = body
        .locals
        .locals
        .iter()
        .map(|l| (l.index, l.ty.get()))
        .collect();
    let vector = *types.get(&id).ok_or(BAD)?;
    let owner = Owner {
        id,
        vector,
        types,
        records,
        region_count: raw["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or(BAD)?,
    };
    if body.locals.arg_count != 0
        || id == 0
        || mode != "Yes"
        || !matches!(start.kind, S::StorageLive(0))
        || !matches!(live.kind,S::StorageLive(k) if k==id)
        || !matches!(dead.kind,S::StorageDead(k) if k==id)
        || !matches!(ret.kind, S::Return)
        || !same_type(result.ty.get(), vector)
        || !same_type(owner.types.get(&0).ok_or(BAD)?, vector)
        || owner.types.len() != body.locals.locals.len()
        || !records.vectors.validate_new_call(new, false)?
    {
        return Err(BAD.into());
    }
    let S::Borrowck(l::Borrowck::FakeRead(first)) = &read.kind else {
        return Err(BAD.into());
    };
    for place in [&new.dest, first, source] {
        owner.check(place)?;
    }
    owner.release(drop, false)?;

    let mut active = BTreeSet::new();
    let mut initialized = BTreeSet::new();
    let mut seen = BTreeSet::from([0, id]);
    let mut pending = None;
    let mut plan = Returned {
        owner: id,
        appends: vec![],
        calls: vec![],
    };
    for statement in middle {
        match &statement.kind {
            S::StorageLive(k) if owner.types.contains_key(k) && seen.insert(*k) => {
                active.insert(*k);
            }
            S::StorageDead(k) if active.remove(k) => {
                initialized.remove(k);
            }
            S::Assign(dest, l::Rvalue::Ref(borrow)) if pending.is_none() => {
                owner.check(&borrow.place)?;
                let loan = local(dest)?;
                let l::Type::Ref(r, inner, l::Mutability::Mut) = dest.ty.get() else {
                    return Err(BAD.into());
                };
                if !active.contains(&loan)
                    || !initialized.insert(loan)
                    || !same_type(inner.get(), vector)
                    || !same_loan(owner.types[&loan], dest.ty.get())
                    || body_region(r).is_none_or(|n| n >= owner.region_count)
                    || local_place_occurrences(raw, loan) != 2
                {
                    return Err(BAD.into());
                }
                pending = Some((statement, loan, borrow));
            }
            S::Call(call) => {
                let dest = local(&call.dest)?;
                if !active.contains(&dest)
                    || !initialized.insert(dest)
                    || !same_type(owner.types[&dest], call.dest.ty.get())
                {
                    return Err(BAD.into());
                }
                let [release, resume] = call.on_unwind.statements.as_slice() else {
                    return Err(CLEANUP.into());
                };
                owner.release(release, true)?;
                if !matches!(resume.kind, S::UnwindResume) {
                    return Err(CLEANUP.into());
                }
                plan.calls.push(call);
                if records.vectors.validate_push_call(call)? {
                    let (reservation, loan, receiver) = pending.take().ok_or(BAD)?;
                    let [l::Operand::Move(arg), l::Operand::Move(value)] =
                        call.call.args.as_slice()
                    else {
                        return Err(BAD.into());
                    };
                    let l::Function::Regular(reference) = &call.call.func;
                    check_borrow(receiver, call.dest.ty.get())?;
                    if local(arg)? != loan
                        || !initialized.remove(&loan)
                        || !same_loan(owner.types[&loan], arg.ty.get())
                        || !initialized.remove(&local(value)?)
                        || !same_type(owner.types[&local(value)?], value.ty.get())
                        || body_region(&reference.generics["regions"][0])
                            .is_none_or(|r| r >= owner.region_count)
                    {
                        return Err(BAD.into());
                    }
                    plan.appends.push(Append {
                        reservation,
                        loan,
                        receiver,
                        call,
                    });
                } else {
                    if pending.is_none()
                        || records.ty(call.dest.ty.get())? != c::Type::UInt(c::UInt::U32)
                    {
                        return Err(BAD.into());
                    }
                    for operand in &call.call.args {
                        match operand {
                            l::Operand::Move(p)
                                if local(p)? != dest
                                    && initialized.remove(&local(p)?)
                                    && same_type(owner.types[&local(p)?], p.ty.get())
                                    && records.ty(p.ty.get())? == c::Type::UInt(c::UInt::U32) => {}
                            l::Operand::Const(v)
                                if records.ty(v.get().ty.get())? == c::Type::UInt(c::UInt::U32) => {
                            }
                            _ => return Err(BAD.into()),
                        }
                    }
                }
            }
            _ => return Err(BAD.into()),
        }
    }
    // Constructor, fake read, final move, conditional drop, reservations
    // and one cleanup per call exhaust every possible owner occurrence.
    if pending.is_some()
        || !active.is_empty()
        || plan.appends.is_empty()
        || plan.appends.len() > c::VECTOR_APPEND_MAX_LENGTH as usize
        || local_place_occurrences(raw, id) != 4 + plan.calls.len() + plan.appends.len()
        || local_place_occurrences(raw, 0) != 1
    {
        return Err(BAD.into());
    }
    Ok(Some(plan))
}
