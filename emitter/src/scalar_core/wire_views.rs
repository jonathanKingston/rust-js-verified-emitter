//! Shared thin borrows of a checked host wire identity.
use super::{RecordContext, Result, l};
use serde_json::{Value, json};
use std::collections::BTreeMap;

impl RecordContext<'_> {
    pub(crate) fn is_wire(&self, ty: &l::Type) -> bool {
        self.wire_scope && self.wire_eligible(ty)
    }

    fn wire_eligible(&self, ty: &l::Type) -> bool {
        matches!(ty, l::Type::Adt(adt) if self.wire_records.contains(&adt.id))
    }
}

pub(super) fn body_region(region: &Value, bound: u64) -> bool {
    region_index(region).is_some_and(|i| i < bound)
}

pub(super) fn same_record(left: &l::Type, right: &l::Type) -> bool {
    matches!((left, right), (l::Type::Adt(a), l::Type::Adt(b)) if a == b)
}

pub(super) fn check_borrow(borrow: &l::Borrow) -> Result<()> {
    if !matches!(borrow.kind, l::BorrowKind::Shared) {
        return Err("checked wire records require a shared borrow".into());
    }
    match &borrow.place.kind {
        l::PlaceKind::Local(_) => {}
        l::PlaceKind::Projection(base, l::Projection::Deref)
            if matches!(base.kind, l::PlaceKind::Local(_))
                && matches!(base.ty.get(), l::Type::Ref(_, referent, l::Mutability::Shared)
                    if same_record(referent.get(), borrow.place.ty.get())) => {}
        _ => return Err("wire borrow requires a local or same-record shared reborrow".into()),
    }
    crate::llbc_storage_plan::validate_unit_metadata(borrow)
}

pub(crate) struct Callee {
    argument: usize,
    record: l::Id,
}

#[allow(dead_code)] // Source admission is called only by shared-unit discovery.
pub(crate) fn callees(
    declarations: &BTreeMap<l::Id, &l::Declaration>,
    records: &RecordContext<'_>,
) -> BTreeMap<l::Id, Result<Callee>> {
    declarations
        .iter()
        .filter_map(|(&id, declaration)| {
            let signature: l::Signature =
                serde_json::from_value(declaration.signature.clone()).ok()?;
            let mut wire_inputs = signature
                .inputs
                .iter()
                .enumerate()
                .filter_map(|(index, ty)| {
                    let l::Type::Ref(region, referent, access) = ty.get() else {
                        return None;
                    };
                    let l::Type::Adt(record) = referent.get() else {
                        return None;
                    };
                    records
                        .wire_eligible(referent.get())
                        .then_some((index, region, access, record.id))
                });
            let (argument, region, access, record) = wire_inputs.next()?;
            let output = signature.output.get();
            let wire_result = records.wire_eligible(output)
                || matches!(output, l::Type::Adt(adt) if records.is_optional(adt)
                    && records.optional_payload(adt).is_ok_and(|payload|
                        payload.is_some_and(|payload| records.wire_eligible(payload.get()))));

            let result = if wire_inputs.next().is_some()
                || signature.inputs.iter().any(|ty|
                    matches!(ty.get(), l::Type::Ref(_, inner, _) if !records.wire_eligible(inner.get())))
                || *access != l::Mutability::Shared
                || *region != json!({"Var":{"Free":0}})
                || declaration.src != "Normal"
                || !declaration.item_meta.is_local
                || declaration.item_meta.is_extern
                || declaration.generics.len() != 6
                || ![
                    "types",
                    "const_generics",
                    "trait_clauses",
                    "outlives",
                    "trait_type_constraints",
                ]
                .iter()
                .all(|name| declaration.generics.get(*name).is_some_and(Vec::is_empty))
                || declaration.generics.get("regions").is_none_or(|regions| {
                    !matches!(regions.as_slice(), [region]
                    if region == &json!({"index":0,"name":region["name"],"variance":"Covariant",
                        "mutability":"Unknown","late_bound":true})
                        && (region["name"].is_null() || region["name"].is_string()))
                })
                || declaration.signature["is_unsafe"] != false
                || declaration.signature["abi"] != "Rust"
                || declaration.signature["is_variadic"] != false
                || declaration
                    .signature
                    .as_object()
                    .is_none_or(|sig| sig.len() != 5)
                || matches!(output, l::Type::Ref(..))
                || wire_result
            {
                Err(
                    "wire callee requires one readonly late-bound region and an owned result"
                        .into(),
                )
            } else {
                Ok(Callee { argument, record })
            };
            Some((id, result))
        })
        .collect()
}

fn region_index(region: &Value) -> Option<u64> {
    (region.as_object()?.len() == 1).then_some(())?;
    region["Body"].as_u64()
}

pub(super) fn call(
    call: &l::CallStatement,
    records: &RecordContext<'_>,
    empty_cleanup: bool,
    bound: Option<u64>,
) -> Result<Option<l::Id>> {
    if !records.wire_scope {
        return Ok(None);
    }
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    let Some(callee) = records.wire_callees.get(&id) else {
        return Ok(None);
    };
    let callee = callee.as_ref().map_err(String::clone)?;
    let regions = reference.generics.get("regions").map(Vec::as_slice);
    if !matches!(regions, Some([r]) if region_index(r)
        .is_some_and(|i| bound.is_none_or(|bound| i < bound)))
        || reference.generics.len() != 4
        || !["types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| reference.generics.get(*key).is_some_and(Vec::is_empty))
        || call.call.safety != "Inherit"
    {
        return Err("wire call requires exact readonly body region instantiation".into());
    }
    if !matches!(call.call.args.get(callee.argument), Some(l::Operand::Move(place) | l::Operand::Copy(place, _))
        if matches!(place.kind, l::PlaceKind::Local(_))
            && matches!(place.ty.get(), l::Type::Ref(r, target, l::Mutability::Shared)
                if region_index(r).is_some_and(|i| bound.is_none_or(|bound| i < bound))
                    && matches!(target.get(),l::Type::Adt(adt) if adt.id == callee.record)))
    {
        return Err("wire call needs a matching shared local loan".into());
    }
    if !empty_cleanup {
        super::cleanup_free_call(call)?;
    }
    Ok(Some(id))
}
