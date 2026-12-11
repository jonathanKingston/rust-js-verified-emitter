//! Source inventory for top-level activation of a two-phase loan of an owned
//! local product's Vec field. The caller still proves initialization, aliases,
//! effects, ordered cleanup and every storage-plan precondition at these sites.
use super::{
    Intrinsics, Result, l,
    push_intrinsic::{body_region, check_borrow, same_loan, same_type},
};
use crate::scalar_core::local_place_occurrences;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Site {
    pub(crate) position: usize,
    pub(crate) statement_id: l::Id,
}

pub(crate) struct Candidate {
    pub(crate) reservation: Site,
    pub(crate) call: Site,
    pub(crate) loan: l::Id,
    pub(crate) owner: l::Id,
    pub(crate) field: usize,
    pub(crate) owner_type: l::Id,
    pub(crate) element: l::Place,
    pub(crate) destination: l::Place,
}

#[derive(Default)]
pub(crate) struct Catalog {
    calls: BTreeMap<usize, Candidate>,
    reservations: BTreeMap<usize, usize>,
}

impl Catalog {
    pub(crate) fn sites(&self) -> impl Iterator<Item = &Candidate> {
        self.calls.values()
    }

    pub(crate) fn at_reservation(&self, position: usize) -> Option<&Candidate> {
        self.at_call(*self.reservations.get(&position)?)
    }

    pub(crate) fn at_call(&self, position: usize) -> Option<&Candidate> {
        self.calls.get(&position)
    }

    pub(crate) fn build(
        source: &l::Source,
        declaration: &l::Declaration,
        vectors: &Intrinsics,
    ) -> Result<Self> {
        let mut catalog = Self::default();
        let Some(raw) = declaration.body.get("Structured") else {
            return Ok(catalog);
        };
        let body: l::StructuredBody = serde_json::from_value(raw.clone())
            .map_err(|error| format!("projected Vec::push body: {error}"))?;
        let statements = &body.body.statements;
        let raw_statements = raw["body"]["statements"]
            .as_array()
            .ok_or("projected Vec::push requires retained statements")?;

        for (position, statement) in statements.iter().enumerate() {
            let l::StatementKind::Call(call) = &statement.kind else {
                continue;
            };
            if !vectors.validate_push_call(call)? {
                continue;
            }
            let [l::Operand::Move(receiver), l::Operand::Move(element)] = call.call.args.as_slice()
            else {
                unreachable!("validated Vec::push arguments");
            };
            let loan = local(receiver).expect("validated Vec::push receiver");
            let Some((reservation, loan_dest, borrow)) = statements[..position]
                .iter()
                .enumerate()
                .find_map(|(index, statement)| match &statement.kind {
                    l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow))
                        if local(dest) == Some(loan) =>
                    {
                        Some((index, dest, borrow))
                    }
                    _ => None,
                })
            else {
                return Err("Vec::push requires its original receiver reservation".into());
            };
            if local(&borrow.place).is_some() {
                // Direct Vec locals belong to the separate scoped append path.
                continue;
            }
            let (owner, owner_type, field) = field_origin(source, &body, &borrow.place)?;
            let item = local(element).expect("validated Vec::push element");
            let unit = local(&call.dest).expect("validated Vec::push destination");
            if [owner, loan, item, unit]
                .into_iter()
                .any(|id| id <= body.locals.arg_count)
                || BTreeSet::from([owner, loan, item, unit]).len() != 4
                || !typed_local(&body, item).is_some_and(|ty| same_type(ty, element.ty.get()))
                || !typed_local(&body, unit).is_some_and(|ty| same_type(ty, call.dest.ty.get()))
            {
                return Err("projected Vec::push requires distinct, typed private locals".into());
            }
            check_borrow(borrow, call.dest.ty.get())?;
            let l::Type::Ref(region, vector, l::Mutability::Mut) = receiver.ty.get() else {
                unreachable!("validated Vec::push receiver type");
            };
            let l::Function::Regular(function) = &call.call.func;
            let instantiated_region = &function.generics["regions"][0];
            let region_count = raw["bound_body_regions"].as_u64();
            if !typed_local(&body, loan).is_some_and(|ty| same_loan(ty, receiver.ty.get()))
                || !same_loan(loan_dest.ty.get(), receiver.ty.get())
                || !same_type(vector.get(), borrow.place.ty.get())
                // The receiver type region and the method's late instantiation
                // are separate in Charon. Both must be scoped to this body.
                || [region, instantiated_region]
                    .into_iter()
                    .any(|r| !matches!((body_region(r), region_count), (Some(id), Some(count)) if id < count))
            {
                return Err("projected Vec::push receiver or body region mismatch".into());
            }
            if local_place_occurrences(raw, loan) != 2
                || !scoped(raw, statements, loan, reservation, position)
                || !scoped(raw, statements, item, position, position)
                || !scoped(raw, statements, unit, position, position)
            {
                return Err("projected Vec::push loan or call temporary escapes its scope".into());
            }
            check_preparation(
                &statements[reservation + 1..position],
                &raw_statements[reservation + 1..position],
                owner,
            )?;
            let site = |position: usize| -> Result<Site> {
                let statement_id = raw_statements[position]["id"]
                    .as_u64()
                    .and_then(|id| id.try_into().ok())
                    .ok_or("projected Vec::push requires original statement identities")?;
                Ok(Site {
                    position,
                    statement_id,
                })
            };
            let value_place = |value: &Value| {
                serde_json::from_value(value.clone())
                    .map_err(|error| format!("projected Vec::push call place: {error}"))
            };
            let raw_call = &raw_statements[position]["kind"]["Call"];
            catalog.reservations.insert(reservation, position);
            catalog.calls.insert(
                position,
                Candidate {
                    reservation: site(reservation)?,
                    call: site(position)?,
                    loan,
                    owner,
                    owner_type,
                    field,
                    element: value_place(&raw_call["call"]["args"][1]["Move"])?,
                    destination: value_place(&raw_call["dest"])?,
                },
            );
        }
        Ok(catalog)
    }
}

fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}

// Ownership-only evidence for a projected loan that never escapes and can
// mutate only through the pinned standard push. This grants no push lowering.
pub(crate) fn cleanup_reservation<'body>(
    statements: &'body [l::Statement],
    position: usize,
    body: &l::StructuredBody,
    raw: &Value,
    vectors: &Intrinsics,
    field_type: &l::Type,
) -> Option<&'body l::CallStatement> {
    let Some(l::StatementKind::Assign(place, l::Rvalue::Ref(borrow))) =
        statements.get(position).map(|statement| &statement.kind)
    else {
        return None;
    };
    let Some(loan) = local(place) else {
        return None;
    };
    let Some(count) = raw["Structured"]["bound_body_regions"].as_u64() else {
        return None;
    };
    let l::Type::Ref(region, vector, l::Mutability::Mut) = place.ty.get() else {
        return None;
    };
    if loan <= body.locals.arg_count
        || !typed_local(body, loan).is_some_and(|ty| same_loan(ty, place.ty.get()))
        || !same_type(vector.get(), field_type)
        || !same_type(borrow.place.ty.get(), field_type)
        || !body_region(region).is_some_and(|id| id < count)
        || local_place_occurrences(raw, loan) != 2
        || !matches!(position.checked_sub(1).and_then(|index| statements.get(index)),
            Some(l::Statement { kind: l::StatementKind::StorageLive(id) }) if *id == loan)
    {
        return None;
    }
    for (index, statement) in statements.iter().enumerate().skip(position + 1) {
        match &statement.kind {
            l::StatementKind::Call(call)
                if matches!(call.call.args.first(), Some(l::Operand::Move(receiver))
                    if local(receiver) == Some(loan) && same_loan(receiver.ty.get(), place.ty.get())) =>
            {
                let l::Function::Regular(function) = &call.call.func;
                let [_, l::Operand::Move(element)] = call.call.args.as_slice() else {
                    return None;
                };
                let mut ends = &statements[index + 1..];
                if matches!(ends.first(), Some(l::Statement {kind:l::StatementKind::StorageDead(id)})
                    if local(element) == Some(*id) && *id != loan)
                {
                    ends = &ends[1..];
                }
                return (vectors.validate_push_call(call) == Ok(true)
                    && check_borrow(borrow, call.dest.ty.get()).is_ok()
                    && function.generics["regions"]
                        .first()
                        .and_then(body_region)
                        .is_some_and(|id| id < count)
                    && matches!(ends.first(),
                        Some(l::Statement { kind: l::StatementKind::StorageDead(id) }) if *id == loan)).then_some(call);
            }
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                if *id != loan => {}
            l::StatementKind::Assign(..)
            | l::StatementKind::Call(_)
            | l::StatementKind::Borrowck(_)
            | l::StatementKind::Drop { .. } => {}
            _ => return None,
        }
    }
    None
}

fn typed_local(body: &l::StructuredBody, id: l::Id) -> Option<&l::Type> {
    let mut matches = body.locals.locals.iter().filter(|local| local.index == id);
    let ty = matches.next()?.ty.get();
    matches.next().is_none().then_some(ty)
}

fn field_origin(
    source: &l::Source,
    body: &l::StructuredBody,
    place: &l::Place,
) -> Result<(l::Id, l::Id, usize)> {
    let wrong = || "projected Vec::push requires a declared direct owned product field".to_owned();
    let l::PlaceKind::Projection(base, l::Projection::Field(None, field)) = &place.kind else {
        return Err(wrong());
    };
    let (Some(owner), l::Type::Adt(record)) = (local(base), base.ty.get()) else {
        return Err(wrong());
    };
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|declaration| declaration.def_id == record.id);
    let declaration = declarations.next().ok_or_else(wrong)?;
    if !typed_local(body, owner).is_some_and(|ty| same_type(ty, base.ty.get()))
        || record.builtin.is_some()
        || record.generics.len() != 4
        || !["regions", "types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| record.generics.get(*key).is_some_and(Vec::is_empty))
        || declarations.next().is_some()
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration
            .generics
            .values()
            .any(|arguments| !arguments.is_empty())
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || !declaration
            .kind
            .as_object()
            .is_some_and(|kind| kind.len() == 1)
    {
        return Err(wrong());
    }
    let ty: l::Untagged<l::Type> =
        serde_json::from_value(declaration.kind["Struct"][*field]["ty"].clone())
            .map_err(|_| wrong())?;
    if !same_type(ty.get(), place.ty.get()) {
        return Err(wrong());
    }
    Ok((owner, record.id, *field))
}

// The normal edge must leave the identified local alone. An intervening call
// may still unwind through the owner, so leave its original edge to the caller.
fn check_preparation(
    statements: &[l::Statement],
    raw_statements: &[Value],
    owner: l::Id,
) -> Result<()> {
    for (statement, raw) in statements.iter().zip(raw_statements) {
        let touches_owner = match &statement.kind {
            l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                if *id != owner =>
            {
                false
            }
            l::StatementKind::Assign(..)
            | l::StatementKind::Borrowck(_)
            | l::StatementKind::PlaceMention(_) => {
                local_place_occurrences(&raw["kind"], owner) != 0
            }
            l::StatementKind::Call(_) => {
                let call = &raw["kind"]["Call"];
                ["call", "dest"]
                    .iter()
                    .any(|key| local_place_occurrences(&call[*key], owner) != 0)
            }
            _ => {
                return Err(
                    "projected Vec::push preparation changes owner scope or control flow".into(),
                );
            }
        };
        if touches_owner {
            return Err("projected Vec::push preparation accesses its owner".into());
        }
    }
    Ok(())
}

fn scoped(
    raw: &Value,
    statements: &[l::Statement],
    id: l::Id,
    first_use: usize,
    last_use: usize,
) -> bool {
    statements[..first_use].iter().any(
        |statement| matches!(statement.kind, l::StatementKind::StorageLive(found) if found == id),
    ) && statements[last_use + 1..].iter().any(
        |statement| matches!(statement.kind, l::StatementKind::StorageDead(found) if found == id),
    ) && storage_mentions(raw, id) == 2
}

fn storage_mentions(raw: &Value, id: l::Id) -> usize {
    match raw {
        Value::Object(fields) => {
            usize::from(
                fields.len() == 1
                    && ["StorageLive", "StorageDead"]
                        .iter()
                        .any(|kind| fields.get(*kind).and_then(Value::as_u64) == Some(id as u64)),
            ) + fields
                .values()
                .map(|value| storage_mentions(value, id))
                .sum::<usize>()
        }
        Value::Array(values) => values.iter().map(|value| storage_mentions(value, id)).sum(),
        _ => 0,
    }
}

#[allow(dead_code)] // The isolated bound is wired by the storage planner separately.
pub(crate) mod capacity;

#[cfg(test)]
mod tests;
