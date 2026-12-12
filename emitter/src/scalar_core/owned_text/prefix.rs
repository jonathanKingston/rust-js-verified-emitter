//! Rust's literal &str Pattern only. Identify the upstream method, trait,
//! implementation and associated StrSearcher before trusting a call site.
//! The source binder check and ownership of the suffix are separate.
use super::{Result, adt, arguments, l, named, parameters, tag};
use crate::scalar_core::{
    RecordContext, cleanup_free_call, local_place_occurrences, optional_records, promoted_str,
    wire_views,
};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

const DECL: &str = "strip_prefix requires the standard str method and &str Pattern implementation";
const CALL: &str = "strip_prefix requires its exact borrowed string instantiation";
const FLOW: &str = "strip_prefix requires a scoped, immediately matched optional text view";

#[derive(Debug)]
pub(crate) struct Target {
    string: l::Id,
    pattern: l::Id,
    implementation: l::Id,
    copy_trait: l::Id,
    copy_impl: l::Id,
}
fn shared(region: &Value, ty: &Value) -> Value {
    tag(json!({"Ref":[region,ty,"Shared"]}))
}
fn reference(id: l::Id, ty: &Value) -> Value {
    json!({"id":id,"generics":arguments(json!([]),json!([ty]))})
}
fn free(i: usize) -> Value {
    json!({"Var":{"Free":i}})
}
fn params(name: Value) -> Value {
    parameters(
        json!([{"index":0,"name":name,"variance":"Unknown","mutability":"Unknown","late_bound":false}]),
    )
}
fn bound(i: usize) -> Value {
    json!({"Var":{"Bound":[i,0]}})
}
fn late() -> Value {
    parameters(
        json!([{"index":0,"name":null,"variance":"Invariant","mutability":"Unknown","late_bound":true}]),
    )
}

fn unique<T>(mut iter: impl Iterator<Item = T>) -> Result<T> {
    let first = iter.next().ok_or(DECL)?;
    if iter.next().is_some() {
        return Err(DECL.into());
    }
    Ok(first)
}

pub(crate) fn identify(
    source: &l::Source,
    string: Option<l::Id>,
    option: Option<l::Id>,
) -> BTreeMap<l::Id, Result<Target>> {
    let candidates=source.translated.fun_decls.iter().flatten().filter(|d|
        matches!(d.item_meta.name.as_slice(),[a,b,_,m] if a.ident()==Some("core")&&b.ident()==Some("str")&&m.ident()==Some("strip_prefix")))
        .collect::<Vec<_>>();
    candidates
        .iter()
        .map(|d| {
            (
                d.def_id,
                if candidates.len() == 1 {
                    check(source, d, string, option)
                } else {
                    Err(DECL.into())
                },
            )
        })
        .collect()
}
fn check(
    source: &l::Source,
    d: &l::Declaration,
    string: Option<l::Id>,
    option: Option<l::Id>,
) -> Result<Target> {
    let string = string.ok_or(DECL)?;
    let view = adt(string, Some("Str"));
    let input = shared(&free(0), &view);
    let generic = tag(json!({"TypeVar":{"Free":0}}));
    let traits = || source.translated.trait_decls.iter().flatten();
    let pattern =
        unique(traits().filter(|t| named(&t.item_meta, &["core", "str", "pattern", "Pattern"])))?;
    let mut trait_params = parameters(json!([]));
    trait_params["types"] = json!([{"index":0,"name":"Self","variance":"Unknown"}]);
    if pattern.details["src"] != "Normal"
        || pattern.details["is_auto"] != false
        || pattern.details["is_unsafe"] != true
        || pattern.details["generics"] != trait_params
        || pattern.item_meta.opacity != "Foreign"
        || pattern.details["impl_restriction"] != "Unrestricted"
        || traits().filter(|t| t.def_id == pattern.def_id).count() != 1
    {
        return Err(DECL.into());
    }
    let pattern = pattern.def_id;
    let mut scope = late();
    scope["types"] = json!([{"index":0,"name":"P","variance":"Contravariant"}]);
    let clauses = d.generics.get("trait_clauses").ok_or(DECL)?;
    let [clause] = clauses.as_slice() else {
        return Err(DECL.into());
    };
    scope["trait_clauses"] = json!([{"clause_id":0,"span":clause["span"],"origin":"WhereClauseOnFn",
        "trait_":{"regions":[],"outlives":[],"skip_binder":reference(pattern,&generic)}}]);
    let mut result = adt(option.ok_or(DECL)?, None);
    result["Untagged"]["Adt"]["generics"]["types"] = json!([input]);
    let inherent = json!({"Impl":{"Ty":{"params":parameters(json!([])),"skip_binder":view,"kind":"InherentImplBlock"}}});
    if d.item_meta.is_local
        || d.item_meta.is_extern
        || d.item_meta.opacity != "Foreign"
        || d.body != "Opaque"
        || !d.item_meta.diagnostic_item.is_null()
        || !matches!(&d.item_meta.name[2],l::PathPart::Other(block) if *block==inherent)
        || d.src != json!({"InherentImpl":{"self_ty":view}})
        || serde_json::to_value(&d.generics).ok() != Some(scope)
        || d.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[input,generic],"output":result})
    {
        return Err(DECL.into());
    }

    let implementations = source.translated.trait_impls.as_deref().ok_or(DECL)?;
    let implementation = |expected: &Value, is_unsafe: bool| -> Result<(l::Id, &Value)> {
        let entry = unique(
            implementations
                .iter()
                .filter(|m| m["impl_trait"] == *expected),
        )?;
        let id = usize::try_from(entry["def_id"].as_u64().ok_or(DECL)?).map_err(|_| DECL)?;
        let meta = &entry["item_meta"];
        if entry["src"] != "Normal"
            || entry["is_unsafe"] != is_unsafe
            || entry["is_negative"] != false
            || meta["is_local"] != false
            || meta["is_extern"] != false
            || meta["opacity"] != "Foreign"
            || implementations.iter().filter(|m| m["def_id"] == id).count() != 1
        {
            return Err(DECL.into());
        }
        Ok((id, entry))
    };
    let target = reference(pattern, &input);
    let (id, entry) = implementation(&target, true)?;
    let binder = params(json!("'b"));
    let path = json!([{"Ident":["core",0]},{"Ident":["str",0]},{"Ident":["pattern",0]},
        {"Impl":{"Trait":{"impl_id":id,"is_negative":false,"impl_trait":tag(json!({
        "params":binder,"skip_binder":reference(pattern,&shared(&bound(0),&view)),"kind":"TraitImplBlock"}))}}}]);
    let method_id = entry["methods"][0]["skip_binder"]["id"]
        .as_u64()
        .ok_or(DECL)?;
    let method = unique(
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .filter(|m| m.def_id as u64 == method_id),
    )?;
    let searcher = unique(
        source
            .translated
            .type_decls
            .iter()
            .flatten()
            .filter(|t| named(&t.item_meta, &["core", "str", "pattern", "StrSearcher"])),
    )?;
    let mut output = adt(searcher.def_id, None);
    output["Untagged"]["Adt"]["generics"]["regions"] = json!([free(1), free(0)]);
    let mut associated = output.clone();
    associated["Untagged"]["Adt"]["generics"]["regions"] = json!([bound(0), free(0)]);
    if entry["generics"] != binder
        || entry["item_meta"]["name"] != path
        || entry["consts"] != json!([])
        || entry["implied_trait_refs"] != json!([])
        || entry["vtable"] != "NotDynCompatible"
        || entry["types"].as_array().is_none_or(|a| a.len() != 1)
        || entry["types"][0]["params"] != params(json!("'a"))
        || entry["types"][0]["kind"] != json!({"TraitType":[pattern,0]})
        || entry["types"][0]["skip_binder"]["value"] != associated
        || entry["methods"]
            != json!([{"params":late(),"skip_binder":{"id":method_id,"generics":
            arguments(json!([free(0),bound(0)]),json!([]))},"kind":{"TraitMethod":[pattern,0]}},null,null,null,null,null,null])
        || method.item_meta.is_local
        || method.item_meta.is_extern
        || method.body != "Opaque"
        || method.item_meta.name.last().and_then(l::PathPart::ident) != Some("into_searcher")
        || method.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":arguments(json!([free(0)]),json!([]))},
            "trait_ref":target,"item_id":0,"reuses_default":false}})
        || method.signature
            != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
            "inputs":[input,shared(&free(1),&view)],"output":output})
    {
        return Err(DECL.into());
    }

    let copy = unique(traits().filter(|t| {
        named(&t.item_meta, &["core", "marker", "Copy"])
            && t.item_meta.lang_item.as_deref() == Some("Copy")
            && t.details["src"] == "Normal"
            && t.details["is_auto"] == false
            && t.details["is_unsafe"] == false
    }))?;
    let (copy_impl, copy_entry) =
        implementation(&reference(copy.def_id, &shared(&free(0), &generic)), false)?;
    let mut copy_params = params(Value::Null);
    copy_params["types"] = json!([{"index":0,"name":"T","variance":"Unknown"}]);
    copy_params["outlives"] =
        json!([{"regions":[],"outlives":[],"skip_binder":[{"Lub":generic},free(0)]}]);
    if copy_entry["generics"] != copy_params
        || copy_entry["methods"] != json!([])
        || traits().filter(|t| t.def_id == copy.def_id).count() != 1
    {
        return Err(DECL.into());
    }
    Ok(Target {
        string,
        pattern,
        implementation: id,
        copy_trait: copy.def_id,
        copy_impl,
    })
}
