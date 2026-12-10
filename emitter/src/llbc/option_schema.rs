//! Exact standard Option metadata shared by source and host-schema witnesses.
//! This recognizes declarations/types only; it grants no constructor, match,
//! reference, destructor or wire-decoding admission.
#![allow(dead_code)] // Shared metadata witness; legacy direct emission does not call it.
use super::{Adt, Id, Source, Type, TypeDeclaration, Untagged};
use crate::option_bindings::{NONE_TAG, SOME_TAG};
use serde_json::json;
type Result<T> = std::result::Result<T, String>;

/// Name candidate only: forged local/extern declarations still reach validation.
pub(crate) fn is_option_decl(declaration: &TypeDeclaration) -> bool {
    let name = &declaration.item_meta.name;
    name.len() == 3
        && name
            .iter()
            .zip(["core", "option", "Option"])
            .all(|(part, expected)| part.ident() == Some(expected))
}
fn check_declaration(declaration: &TypeDeclaration) -> Result<()> {
    let refusal = || "invalid standard Option declaration".to_string();
    if declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.lang_item.as_deref() != Some("Option")
        || declaration.item_meta.diagnostic_item != "Option"
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || declaration.kind.as_object().is_none_or(|o| o.len() != 1)
        || serde_json::to_value(&declaration.generics).ok()
            != Some(json!({
                "regions":[],"types":[{"index":0,"name":"T","variance":"Covariant"}],
                "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
            }))
    {
        return Err(refusal());
    }
    let variants = declaration.kind["Enum"].as_array().ok_or_else(refusal)?;
    let [none, some] = variants.as_slice() else {
        return Err(refusal());
    };
    if none["id"] != json!(NONE_TAG)
        || none["name"] != "None"
        || none["fields"] != json!([])
        || none["discriminant"] != json!({"Signed":["Isize",NONE_TAG.to_string()]})
        || some["id"] != json!(SOME_TAG)
        || some["name"] != "Some"
        || some["discriminant"] != json!({"Signed":["Isize",SOME_TAG.to_string()]})
        || some["fields"].as_array().is_none_or(|fields| {
            fields.len() != 1
                || fields[0]["name"] != "_0"
                || fields[0]["is_positional"] != true
                || fields[0]["ty"] != json!({"Untagged":{"TypeVar":{"Free":0}}})
        })
    {
        return Err(refusal());
    }
    Ok(())
}
/// Find the one checked standard declaration, without pinning producer IDs.
pub(crate) fn identify(source: &Source) -> Result<Option<Id>> {
    let mut found = None;
    for declaration in source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|t| is_option_decl(t))
    {
        check_declaration(declaration)?;
        if found.replace(declaration.def_id).is_some() {
            return Err("duplicate standard Option declaration".into());
        }
    }
    Ok(found)
}
/// Return the actual payload type only for this exact standard declaration.
pub(crate) fn payload(declaration: &TypeDeclaration, adt: &Adt) -> Result<Option<Untagged<Type>>> {
    if !is_option_decl(declaration) {
        return Ok(None);
    }
    check_declaration(declaration)?;
    if declaration.def_id != adt.id
        || adt.builtin.is_some()
        || adt.generics.len() != 4
        || !["regions", "const_generics", "trait_refs"]
            .iter()
            .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
    {
        return Err("invalid standard Option arguments".into());
    }
    let Some([payload]) = adt.generics.get("types").map(Vec::as_slice) else {
        return Err("standard Option requires one payload type".into());
    };
    serde_json::from_value::<Untagged<Type>>(payload.clone())
        .map(Some)
        .map_err(|_| "malformed standard Option payload type".into())
}
