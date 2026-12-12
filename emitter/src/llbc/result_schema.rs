//! Standard Result metadata for declaring checked host returns.
//! This validates the source shape before any Core or JavaScript lowering.
#![allow(dead_code)] // The default emitter uses its own existing Result path.

use super::{Adt, PathPart, Source, Type, TypeDeclaration, Untagged};
use serde_json::json;

type Result<T> = std::result::Result<T, String>;

pub(super) fn is_result(decl: &TypeDeclaration) -> bool {
    let name = &decl.item_meta.name;
    name.len() == 3
        && name
            .iter()
            .zip(["core", "result", "Result"])
            .all(|(part, expected)| part.ident() == Some(expected))
}

fn check_declaration(decl: &TypeDeclaration) -> Result<()> {
    let refusal = "invalid standard Result declaration";
    if decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.item_meta.lang_item.is_some()
        || decl.item_meta.diagnostic_item != "Result"
        || decl.item_meta.opacity != "Foreign"
        || decl.src != "Normal"
        || decl.ptr_metadata != "None"
        || decl.item_meta.name.iter().any(|part| {
            !matches!(part, PathPart::Ident { ident: (_, disambiguator) } if *disambiguator == 0)
        })
        || decl.kind.as_object().is_none_or(|kind| kind.len() != 1)
        || serde_json::to_value(&decl.generics).ok()
            != Some(json!({
                "regions":[],
                "types":[
                    {"index":0,"name":"T","variance":"Covariant"},
                    {"index":1,"name":"E","variance":"Covariant"}
                ],
                "const_generics":[],"trait_clauses":[],"outlives":[],"trait_type_constraints":[]
            }))
    {
        return Err(refusal.into());
    }
    let Some([ok, err]) = decl.kind["Enum"].as_array().map(Vec::as_slice) else {
        return Err(refusal.into());
    };
    for (tag, name, variant) in [(0, "Ok", ok), (1, "Err", err)] {
        let Some([field]) = variant["fields"].as_array().map(Vec::as_slice) else {
            return Err(refusal.into());
        };
        if variant["id"] != tag
            || variant["name"] != name
            || variant["discriminant"] != json!({"Signed":["Isize",tag.to_string()]})
            || field["name"] != "_0"
            || field["is_positional"] != true
            || field["ty"] != json!({"Untagged":{"TypeVar":{"Free":tag}}})
        {
            return Err(refusal.into());
        }
    }
    Ok(())
}

pub(crate) fn identify(source: &Source) -> Result<Option<&TypeDeclaration>> {
    let mut declarations = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .filter(|decl| is_result(decl));
    let found = declarations.next();
    if let Some(decl) = found {
        check_declaration(decl)?;
        if declarations.next().is_some() {
            return Err("duplicate standard Result declaration".into());
        }
    }
    Ok(found)
}

pub(crate) fn payloads(decl: &TypeDeclaration, adt: &Adt) -> Result<Option<[Untagged<Type>; 2]>> {
    if !is_result(decl) {
        return Ok(None);
    }
    check_declaration(decl)?;
    if decl.def_id != adt.id
        || adt.builtin.is_some()
        || adt.generics.len() != 4
        || !["regions", "const_generics", "trait_refs"]
            .iter()
            .all(|key| adt.generics.get(*key).is_some_and(Vec::is_empty))
    {
        return Err("invalid standard Result arguments".into());
    }
    let Some([ok, err]) = adt.generics.get("types").map(Vec::as_slice) else {
        return Err("standard Result requires exactly two payload types".into());
    };
    let decode = |ty: &serde_json::Value| {
        serde_json::from_value(ty.clone()).map_err(|_| "malformed standard Result payload type")
    };
    Ok(Some([decode(ok)?, decode(err)?]))
}
