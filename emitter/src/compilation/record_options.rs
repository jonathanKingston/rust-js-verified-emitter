//! Additional source checks for the unhosted optional record boundary.
//! The normal LLBC unit builder checks layouts, moves and each projection.
use crate::{
    llbc as l,
    scalar_core::{dispatch_prefix::nominals, readonly_host_leaf},
};
use serde_json::{Value, json};

const BAD: &str = "expected a closed public optional record source";

fn copies(source: &l::Source, body: &Value) -> Result<(), String> {
    // Inspect raw evidence before the typed operand's ignored trait field
    // can be used to disguise a record copy or an unrelated implementation.
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let boolean = json!({"Untagged":{"Scalar":"Bool"}});
    let mut u32_copy = None;
    let mut bool_copy = None;
    readonly_host_leaf::check_copies(body, |place, witness| {
        let expected = if place["ty"] == word {
            if u32_copy.is_none() {
                u32_copy = Some(readonly_host_leaf::copy_u32(source)?);
            }
            &u32_copy
        } else if place["ty"] == boolean {
            if bool_copy.is_none() {
                bool_copy = Some(readonly_host_leaf::copy_bool(source)?);
            }
            &bool_copy
        } else {
            return Err(BAD.into());
        };
        if expected.as_ref() != Some(witness) {
            return Err("invalid optional record Copy witness".into());
        }
        Ok(())
    })
}

pub fn check(source: &l::Source, spec: &[u8]) -> Result<(), String> {
    let manifest = super::checked_manifest(spec)?;
    let t = &source.translated;
    if !matches!(manifest.boundary, super::BoundarySpec::Scalars)
        || t.fun_decls.iter().flatten().any(|d| d.item_meta.is_extern)
        || t.trait_impls.as_ref().is_none_or(|v| {
            v.iter()
                .enumerate()
                .any(|(i, d)| !d.is_null() && d["def_id"] != i)
        })
    {
        return Err(BAD.into());
    }
    for name in &manifest.roots {
        let mut roots = t.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let d = roots.next().ok_or(BAD)?;
        if roots.next().is_some()
            || !nominals::closed_local(d)
            || !d.item_meta.attr_info.public
            || !std::ptr::eq(nominals::function(source, d.def_id)?, d)
            || d.src != "Normal"
            || d.signature["abi"] != "Rust"
            || d.signature["is_unsafe"] != false
            || d.body.as_object().is_none_or(|m| m.len() != 1)
            || !matches!(d.item_meta.name.as_slice(),[l::PathPart::Ident{ident:(owner,a)},l::PathPart::Ident{ident:(_,b)}] if owner==&t.crate_name && a==0 && b==0)
        {
            return Err(BAD.into());
        }
        copies(source, &d.body)?;
    }
    Ok(())
}
