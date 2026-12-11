//! Shared structural recognition for a pure u32 identity enum conversion.
use super::{
    Adt, Aggregate, Block, Body, Borrowck, ConstantKind, Declaration, Id, IntegerConstant, Operand,
    Place, PlaceKind, Rvalue, Scrutinee, StatementKind, Type,
};
use std::collections::{BTreeMap, BTreeSet};

const OK_TAG: Id = 0;
const ERR_TAG: Id = 1;

fn statements(block: &Block) -> impl Iterator<Item = &StatementKind> {
    block
        .statements
        .iter()
        .map(|statement| &statement.kind)
        .filter(|kind| {
            !matches!(
                kind,
                StatementKind::StorageLive(_)
                    | StatementKind::StorageDead(_)
                    | StatementKind::PlaceMention(_)
                    | StatementKind::Borrowck(Borrowck::FakeRead(_))
            )
        })
}

fn local_of_type(place: &Place, local: Id, layout: &Adt) -> bool {
    matches!(place.kind, PlaceKind::Local(id) if id == local)
        && matches!(place.ty.get(), Type::Adt(ty) if ty == layout)
}

fn operand_reads(operand: &Operand, id: Id) -> bool {
    matches!(operand, Operand::Copy(place, _) | Operand::Move(place)
        if matches!(place.kind, PlaceKind::Local(local) if local == id))
}

// Charon may share the return of one arm with the tail of the block.
// Every reachable arm must be just a payload constructor and Result return.
pub(crate) fn identity_converter(
    decl: &Declaration,
    result: &Adt,
    action: &Adt,
    variants: &BTreeMap<Id, u32>,
) -> Result<bool, String> {
    let body = serde_json::from_value(decl.body.clone())
        .map_err(|error| format!("unsupported LLBC shape: {error}"))?;
    let Body::Structured(body) = body else {
        return Ok(false);
    };
    let mut body_statements = statements(&body.body);
    let Some(StatementKind::Switch(decode)) = body_statements.next() else {
        return Ok(false);
    };
    let Scrutinee::Value(input) = &decode.data.scrutinee else {
        return Ok(false);
    };
    if body.locals.arg_count != 1
        || !operand_reads(input, 1)
        || !input.ty().unsigned("U32")
        || decode.data.branches.len() != variants.len()
        || decode.branches.len() != variants.len() + 1
    {
        return Ok(false);
    }
    let Some(fallback) = decode.data.fallback else {
        return Ok(false);
    };
    let Some(default) = decode.branches.get(fallback) else {
        return Ok(false);
    };
    let tail: Vec<_> = body_statements.collect();
    if !matches!(returned_payload(default, &tail, result, ERR_TAG),
        Some((unit, None)) if unit.builtin.as_deref() == Some("Tuple")
            && unit.generics.values().all(Vec::is_empty))
    {
        return Ok(false);
    }
    let mut seen = BTreeSet::new();
    Ok(decode.data.branches.iter().all(|(label, index)| {
        let Some(arm) = decode.branches.get(*index) else {
            return false;
        };
        let label = label.get();
        let ConstantKind::Integer(IntegerConstant::Unsigned(width, value)) = &label.kind else {
            return false;
        };
        let Some((adt, Some(variant))) = returned_payload(arm, &tail, result, OK_TAG) else {
            return false;
        };
        *index != fallback
            && adt == action
            && label.ty.get().unsigned("U32")
            && width == "U32"
            && variants
                .get(&variant)
                .is_some_and(|tag| value.parse::<u32>() == Ok(*tag))
            && seen.insert(variant)
    }))
}

fn returned_payload<'a>(
    arm: &'a Block,
    tail: &[&'a StatementKind],
    result: &Adt,
    tag: Id,
) -> Option<(&'a Adt, Option<Id>)> {
    let arm: Vec<_> = statements(arm).collect();
    let body = if arm.is_empty() { tail } else { &arm };
    let [
        StatementKind::Assign(
            temp,
            Rvalue::Aggregate(Aggregate::Adt(payload, payload_variant, None), fields),
        ),
        StatementKind::Assign(
            dest,
            Rvalue::Aggregate(Aggregate::Adt(adt, Some(variant), None), fields_of_result),
        ),
        StatementKind::Return,
    ] = body
    else {
        return None;
    };
    let (PlaceKind::Local(local), [Operand::Move(value)]) =
        (&temp.kind, fields_of_result.as_slice())
    else {
        return None;
    };
    if *local < 2
        || !local_of_type(temp, *local, payload)
        || !local_of_type(value, *local, payload)
        || !local_of_type(dest, 0, result)
        || adt != result
        || *variant != tag
        || !fields.is_empty()
    {
        return None;
    }
    Some((payload, *payload_variant))
}
