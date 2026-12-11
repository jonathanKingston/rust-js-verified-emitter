//! Exact call-site checks for the approved primitive host declarations.
use super::{RecordContext, Result, c, l};
use serde_json::Value;

pub(crate) struct HostSignature {
    pub(crate) capability: c::HostCapabilityId,
    pub(crate) parameters: Vec<c::Type>,
    pub(crate) result: c::Type,
}

pub(crate) fn target(
    call: &l::CallStatement,
    records: &RecordContext<'_>,
) -> Result<Option<l::Id>> {
    target_with_cleanup(call, records, false)
}

pub(crate) fn target_with_cleanup(
    call: &l::CallStatement,
    records: &RecordContext<'_>,
    fresh_record_cleanup: bool,
) -> Result<Option<l::Id>> {
    let l::Function::Regular(reference) = &call.call.func;
    let l::FunctionKind::Fun(id) = reference.kind;
    let Some(&region_count) = records.host_regions.get(&id) else {
        return Ok(None);
    };
    let regions = reference
        .generics
        .get("regions")
        .ok_or("missing host call regions")?;
    if reference.generics.len() != 4
        || regions.len() != region_count
        || regions.iter().any(|region| body_region(region).is_none())
        || !["types", "const_generics", "trait_refs"]
            .iter()
            .all(|key| reference.generics.get(*key).is_some_and(Vec::is_empty))
        || call.call.safety != "Inherit"
    {
        return Err("host call requires exact readonly region instantiation".into());
    }
    if !fresh_record_cleanup {
        super::cleanup_free_call(call)?;
    }
    Ok(Some(id))
}

fn body_region(region: &Value) -> Option<u64> {
    if region.as_object()?.len() != 1 {
        return None;
    }
    region.get("Body")?.as_u64()
}

pub(super) fn check_regions(call: &l::CallStatement, region_count: u64) -> Result<()> {
    let l::Function::Regular(reference) = &call.call.func;
    if reference.generics["regions"]
        .iter()
        .any(|region| body_region(region).is_none_or(|index| index >= region_count))
    {
        return Err("host call region out of scope".into());
    }
    Ok(())
}

pub(super) fn check_text_operand(argument: &l::Operand, region_count: u64) -> Result<()> {
    let place = match argument {
        l::Operand::Copy(place, _) | l::Operand::Move(place) => place,
        _ => return Err("host text argument requires a checked readonly local".into()),
    };
    let l::Type::Ref(region, referent, l::Mutability::Shared) = place.ty.get() else {
        return Err("host text argument requires an immutable borrow".into());
    };
    if !matches!(place.kind, l::PlaceKind::Local(_))
        || !super::promoted_str::is_str(referent.get())
        || body_region(region).is_none_or(|index| index >= region_count)
    {
        return Err("host text argument region or place mismatch".into());
    }
    Ok(())
}
