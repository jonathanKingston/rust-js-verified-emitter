//! Shared LLBC admission for immutable string constants. The fat pointer is
//! erased only after checking the same declaration, content and byte length.
use super::{RecordContext, Result, c, l, ty};
use serde_json::json;

fn str_adt(ty: &l::Type) -> Option<&l::Adt> {
    match ty {
        l::Type::Adt(adt)
            if adt.builtin.as_deref() == Some("Str")
                && adt.generics.len() == 4
                && ["regions", "types", "const_generics", "trait_refs"]
                    .iter()
                    .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty)) =>
        {
            Some(adt)
        }
        _ => None,
    }
}

fn shared_adt(ty: &l::Type) -> Option<&l::Adt> {
    match ty {
        l::Type::Ref(_, ty, l::Mutability::Shared) => str_adt(ty.get()),
        _ => None,
    }
}

pub(crate) fn shared_ref(ty: &l::Type) -> bool {
    shared_adt(ty).is_some()
}

pub(crate) fn is_str(ty: &l::Type) -> bool {
    str_adt(ty).is_some()
}

fn borrow_place(borrow: &l::Borrow) -> Result<(&l::GlobalRef, &l::Adt)> {
    let l::PlaceKind::Global(reference) = &borrow.place.kind else {
        return Err("promoted string requires a global place".into());
    };
    let Some(place_type) = str_adt(borrow.place.ty.get()) else {
        return Err("promoted string requires a shared Str borrow".into());
    };
    if !matches!(borrow.kind, l::BorrowKind::Shared) {
        return Err("promoted string requires a shared Str borrow".into());
    }
    if reference.generics != json!({"regions":[],"types":[],"const_generics":[],"trait_refs":[]}) {
        return Err("promoted string refuses global generic arguments".into());
    }
    Ok((reference, place_type))
}

pub(crate) fn reborrow(borrow: &l::Borrow) -> Result<&l::Place> {
    let l::PlaceKind::Projection(base, l::Projection::Deref) = &borrow.place.kind else {
        return Err("string reborrow requires a shared local dereference".into());
    };
    let l::PlaceKind::Local(id) = base.kind else {
        return Err("string reborrow requires a shared local dereference".into());
    };
    let string_type = str_adt(borrow.place.ty.get());
    if !matches!(borrow.kind, l::BorrowKind::Shared)
        || string_type.is_none()
        || shared_adt(base.ty.get()) != string_type
    {
        return Err("string reborrow does not preserve its input type".into());
    }
    let metadata = borrow
        .ptr_metadata
        .get("Read")
        .filter(|_| {
            borrow
                .ptr_metadata
                .as_object()
                .is_some_and(|value| value.len() == 1)
        })
        .ok_or("string reborrow requires fat pointer metadata read")?;
    let metadata: l::Place = serde_json::from_value(metadata.clone())
        .map_err(|_| "malformed string reborrow pointer metadata")?;
    let l::PlaceKind::Projection(meta_base, l::Projection::PtrMetadata) = metadata.kind else {
        return Err("string reborrow requires pointer metadata projection".into());
    };
    if !matches!(meta_base.kind, l::PlaceKind::Local(other) if id == other)
        || shared_adt(meta_base.ty.get()) != string_type
        || ty(metadata.ty.get()) != Ok(c::Type::UInt(c::UInt::Usize))
    {
        return Err("string reborrow pointer metadata base/type mismatch".into());
    }
    Ok(base)
}

pub(crate) fn literal<'source>(
    borrow: &l::Borrow,
    records: &RecordContext<'source>,
) -> Result<&'source str> {
    let (reference, place_type) = borrow_place(borrow)?;
    let global = *records
        .promoted_globals
        .get(&reference.id)
        .ok_or("unknown promoted string global")?;
    let path = global.item_meta["name"].as_array();
    let promoted = path.and_then(|parts| parts.last()).is_some_and(|part| {
        let index = part.pointer("/Builtin/1").and_then(|id| id.as_u64());
        index.is_some_and(|id| *part == json!({"Builtin":["PromotedConst", id]}))
    });
    if !promoted
        || global.global_kind != "AnonConst"
        || global.src != "Normal"
        || global.item_meta["is_local"] != true
        || global.item_meta["is_extern"] != false
        || global.item_meta["opacity"] != "Transparent"
        || global.generics
            != json!({
                "regions":[],"types":[],"const_generics":[],"trait_clauses":[],
                "outlives":[],"trait_type_constraints":[]
            })
    {
        return Err("promoted string requires a local nongeneric anonymous constant".into());
    }
    let l::Untagged::Untagged(decl_ty) =
        serde_json::from_value::<l::Untagged<l::Type>>(global.ty.clone())
            .map_err(|_| "malformed promoted string declaration type")?;
    if str_adt(&decl_ty) != Some(place_type) {
        return Err("promoted string declaration type mismatch".into());
    }
    // Read the literal as a Rust str directly from JSON's decoded string. This
    // preserves embedded NUL, Unicode and line breaks without a second decode.
    let constant = global
        .value
        .pointer("/Untagged")
        .ok_or("malformed promoted string constant")?;
    let text = constant
        .pointer("/kind/Str")
        .and_then(|value| value.as_str())
        .ok_or("promoted string requires a string literal value")?;
    if constant["ty"] != global.ty
        || constant["kind"]
            .as_object()
            .is_none_or(|kind| kind.len() != 1)
    {
        return Err("promoted string literal type or kind mismatch".into());
    }
    if records.shared_profile == Some(c::PointerWidth::Bits32)
        && text.len() as u64 > u64::from(u32::MAX)
    {
        return Err("promoted string length exceeds source usize".into());
    }
    let metadata = json!({"Untagged": {
        "kind":{"Integer":{"Unsigned":["Usize", text.len().to_string()]}},
        "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}
    }});
    if global.ptr_metadata != metadata || borrow.ptr_metadata != json!({"Const":metadata}) {
        return Err("promoted string UTF-8 byte length metadata mismatch".into());
    }
    Ok(text)
}
