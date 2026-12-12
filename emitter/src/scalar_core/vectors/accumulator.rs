//! Bind a fresh local vector advanced by one direct push site. The item is
//! moved from a different record in the reservation window. The text-owner
//! pass checks that move, the payload's other projections and all cleanup.
//! The CFG still checks initialization on loop back edges and joins.
use super::{
    Result,
    bounded_map::observations::Append,
    l,
    push_intrinsic::{check_borrow, same_loan, same_type},
};
use crate::scalar_core::{RecordContext, local_place_occurrences, owned_text::prefix, wire_views};
use serde_json::Value;
use std::collections::BTreeSet;

const BAD: &str = "expected a fresh private accumulator with a disjoint element move";

fn local(p: &l::Place) -> Result<l::Id> {
    if let l::PlaceKind::Local(id) = p.kind {
        Ok(id)
    } else {
        Err(BAD.into())
    }
}
fn candidate<'a>(
    block: &'a l::Block,
    records: &RecordContext<'_>,
    found: &mut Vec<(&'a l::Block, usize)>,
) {
    for (i, s) in block.statements.iter().enumerate() {
        match &s.kind {
            l::StatementKind::Loop(b) => candidate(b, records, found),
            l::StatementKind::Switch(sw) => {
                for b in &sw.branches {
                    candidate(b, records, found)
                }
            }
            l::StatementKind::Call(c) => {
                let l::Function::Regular(f) = &c.call.func;
                let l::FunctionKind::Fun(id) = f.kind;
                if records.vectors.pushes.contains_key(&id) {
                    found.push((block, i));
                }
            }
            _ => {}
        }
    }
}

// Count all non-cleanup occurrences, including places in positions ignored
// by the typed decoder. The scoped owner pass separately authenticates every
// normal and exceptional drop and the CFG checks the release on each exit.
fn uses(v: &Value, id: l::Id) -> usize {
    match v {
        Value::Object(o) => {
            usize::from(o.len() == 1 && o.get("Local").and_then(Value::as_u64) == Some(id as u64))
                + o.iter()
                    .filter(|(key, _)| !matches!(key.as_str(), "on_unwind" | "Drop"))
                    .map(|(_, v)| uses(v, id))
                    .sum::<usize>()
        }
        Value::Array(a) => a.iter().map(|v| uses(v, id)).sum(),
        _ => 0,
    }
}

// A single constructor with a matching fake read, the checked reservation
// and a single outgoing move exhaust the owner's four non-cleanup uses.
fn inventory(
    b: &l::Block,
    owner: l::Id,
    ty: &l::Type,
    records: &RecordContext<'_>,
) -> Result<(usize, usize)> {
    let mut count = (0, 0);
    for (i, s) in b.statements.iter().enumerate() {
        let branches = match &s.kind {
            l::StatementKind::Loop(body) => std::slice::from_ref(body),
            l::StatementKind::Switch(sw) => sw.branches.as_slice(),
            l::StatementKind::Call(c) if matches!(c.dest.kind,l::PlaceKind::Local(k) if k==owner) =>
            {
                if !records.vectors.matches_new_call(c)?
                    || !same_type(c.dest.ty.get(), ty)
                    || !matches!(i.checked_sub(1).map(|n|&b.statements[n].kind),Some(l::StatementKind::StorageLive(k)) if *k==owner)
                    || !matches!(b.statements.get(i+1).map(|s|&s.kind),Some(l::StatementKind::Borrowck(l::Borrowck::FakeRead(p))) if matches!(p.kind,l::PlaceKind::Local(k) if k==owner) && same_type(p.ty.get(),ty))
                {
                    return Err(BAD.into());
                }
                count.0 += 1;
                continue;
            }
            l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Move(p), mode)) if matches!(p.kind,l::PlaceKind::Local(k) if k==owner) =>
            {
                if mode != "Yes"
                    || local(dest)? == owner
                    || !same_type(dest.ty.get(), ty)
                    || !same_type(p.ty.get(), ty)
                {
                    return Err(BAD.into());
                }
                count.1 += 1;
                continue;
            }
            _ => continue,
        };
        for child in branches {
            let (created, moved) = inventory(child, owner, ty, records)?;
            count.0 += created;
            count.1 += moved;
        }
    }
    Ok(count)
}

pub(in crate::scalar_core) fn find<'a>(
    body: &'a l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
) -> Result<Option<Append<'a>>> {
    if records.pattern_source.is_none() || records.owned_text.patterns.is_empty() {
        return Ok(None);
    }
    let mut found = vec![];
    candidate(&body.body, records, &mut found);
    let [(block, i)] = found.as_slice() else {
        return Ok(None);
    };
    let l::StatementKind::Call(call) = &block.statements[*i].kind else {
        return Err(BAD.into());
    };
    let [l::Operand::Move(receiver), l::Operand::Move(item)] = call.call.args.as_slice() else {
        return Ok(None);
    };
    if *i < 5
        || !matches!(block.statements[*i-3].kind,
        l::StatementKind::Assign(_,l::Rvalue::Ref(ref b)) if matches!(b.place.kind,l::PlaceKind::Local(_)))
    {
        return Ok(None);
    }
    let plan = prefix::Plan::build(body, raw, records)?;
    if !plan.has_fields() {
        return Ok(None);
    }
    if !records.vectors.validate_push_call(call)? {
        return Err(BAD.into());
    }
    let seq = &block.statements;
    let reservation = &seq[*i - 3];
    let l::StatementKind::Assign(to, l::Rvalue::Ref(borrow)) = &reservation.kind else {
        return Err(BAD.into());
    };
    let l::StatementKind::Assign(dest, l::Rvalue::Use(l::Operand::Move(source), mode)) =
        &seq[*i - 1].kind
    else {
        return Err(BAD.into());
    };
    let l::PlaceKind::Projection(base, l::Projection::Field(None, _)) = &source.kind else {
        return Err(BAD.into());
    };
    let loan = local(receiver)?;
    let owner = local(&borrow.place)?;
    let row = local(base)?;
    let argument = local(item)?;
    let unit = local(&call.dest)?;
    let group = [loan, owner, row, argument, unit];
    let formal = |id: usize| {
        body.locals
            .locals
            .get(id)
            .map(|slot| slot.ty.get())
            .ok_or(BAD)
    };
    let range = raw["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or(BAD)?;
    let l::Type::Ref(r, vector, l::Mutability::Mut) = receiver.ty.get() else {
        return Err(BAD.into());
    };
    let l::Function::Regular(f) = &call.call.func;
    check_borrow(borrow, call.dest.ty.get())?;
    if group.into_iter().any(|id| id <= body.locals.arg_count)
        || BTreeSet::from(group).len() != group.len()
        || !plan.field_owner(row)
        || mode != "Yes"
        || local(to)? != loan
        || local(dest)? != argument
        || !same_loan(formal(loan)?, receiver.ty.get())
        || !same_loan(to.ty.get(), receiver.ty.get())
        || !same_type(formal(row)?, base.ty.get())
        || !same_type(formal(owner)?, vector.get())
        || !same_type(vector.get(), borrow.place.ty.get())
        || !same_type(formal(argument)?, item.ty.get())
        || !same_type(dest.ty.get(), item.ty.get())
        || !same_type(source.ty.get(), item.ty.get())
        || !same_type(formal(unit)?, call.dest.ty.get())
        || !wire_views::body_region(r, range)
        || !wire_views::body_region(&f.generics["regions"][0], range)
        || local_place_occurrences(raw, loan) != 2
        || uses(&raw["Structured"]["body"], owner) != 4
        || inventory(&body.body, owner, vector.get(), records)? != (1, 1)
    {
        return Err(BAD.into());
    }
    for (n, id) in [unit, loan, argument].into_iter().enumerate() {
        if !matches!(seq[*i-[5,4,2][n]].kind,l::StatementKind::StorageLive(k) if k==id)
            || !matches!(seq.get(*i+3-n).map(|s|&s.kind),Some(l::StatementKind::StorageDead(k)) if *k==id)
        {
            return Err(BAD.into());
        }
    }
    Ok(Some(Append {
        reservation,
        receiver: borrow,
        call,
        loan,
    }))
}
