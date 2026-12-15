//! Resolve the standard `[T; N] -> [T] -> usize` indexing chain. The two
//! Index implementations have different where clauses. Only the terminal
//! SliceIndex operation is shared with byte slices.
use super::*;

const STANDARD: &str = "fixed array requires the standard array and slice Index implementations";

fn id(value: &Value) -> Result<l::Id> {
    source_id(value).ok_or_else(|| STANDARD.into())
}

fn index_path(path: &[l::PathPart], array: bool) -> Option<&Value> {
    match path {
        [a, b, l::PathPart::Other(p)]
            if array && a.ident() == Some("core") && b.ident() == Some("array") =>
        {
            Some(p)
        }
        [a, b, c, l::PathPart::Other(p)]
            if !array
                && a.ident() == Some("core")
                && b.ident() == Some("slice")
                && c.ident() == Some("index") =>
        {
            Some(p)
        }
        _ => None,
    }
}

// Validate the method signature, impl metadata and the back-link from
// the trait table to this precise declaration. Only spans are irrelevant.
fn implementation(
    source: &l::Source,
    array: bool,
    index: l::Id,
    constraint: l::Id,
) -> Result<(l::Id, l::Id)> {
    let mut candidates = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter_map(|decl| {
            let (method, path) = decl.item_meta.name.split_last()?;
            let path = index_path(path, array)?;
            (method.ident() == Some("index")
                && source_id(&decl.src["TraitImpl"]["trait_ref"]["id"]) == Some(index))
            .then_some((decl, path))
        });
    let (decl, path) = candidates.next().ok_or(STANDARD)?;
    if candidates.next().is_some()
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || decl.body != "Opaque"
        || decl.item_meta.opacity != "Foreign"
    {
        return Err(STANDARD.into());
    }
    let owner = id(&decl.src["TraitImpl"]["impl_ref"]["id"])?;
    let length = |var| tagged(json!({"kind":{"Var":var},"ty":uint()}));
    let container = |element, var| {
        if array {
            tagged(json!({"Array":[element,length(var),null]}))
        } else {
            slice(element)
        }
    };
    let requirement = |element, idx, output| {
        if array {
            json!([slice(element), idx, output])
        } else {
            json!([idx, slice(element), output])
        }
    };
    let constraint_types = requirement(free(0), free(1), free(2));
    let mut params = parameters(json!([]), type_params(&["T", "I", "Clause0_Output"]));
    if array {
        params["const_generics"] = json!([{"index":0,"name":"N","ty":uint()}]);
    }
    params["trait_clauses"] = json!([where_clause(constraint, constraint_types.clone())]);
    let mut bound_params = params.clone();
    bound_params["trait_clauses"] = json!([where_clause(
        constraint,
        requirement(bound(1, 0), bound(1, 1), bound(1, 2))
    )]);
    let expected_path = json!({"Impl":{"Trait":{"impl_id":owner,"is_negative":false,
    "impl_trait":{"Untagged":{"params":bound_params,"kind":"TraitImplBlock",
        "skip_binder":{"id":index,"generics":args(json!([
            container(bound(0,0),json!({"Bound":[0,0]})),bound(0,1),bound(0,2)
        ]))}}}}}});
    let path_ok = |p: &Value| {
        without_span(
            p.clone(),
            "/Impl/Trait/impl_trait/Untagged/params/trait_clauses/0",
        ) == expected_path
    };
    let normalized = |p: Value| without_span(p, "/trait_clauses/0");
    let mut method_params = params.clone();
    let r = json!({"Var":{"Free":0}});
    method_params["regions"] = method_regions();
    method_params["outlives"] = outlives(&[0, 2], r.clone());
    let method_ref = |regions| {
        let clause = binder_value(
            json!({"Clause":[{"Free":0},{"regions":[]}]}),
            constraint,
            args(constraint_types.clone()),
        );
        let mut generics = arguments(regions, json!([free(0), free(1), free(2)]), json!([clause]));
        if array {
            generics["const_generics"] = json!([length(json!({"Free":0}))]);
        }
        generics
    };
    let receiver = container(free(0), json!({"Free":0}));
    let used = json!({"id":index,"generics":args(json!([receiver,free(1),free(2)]))});
    if !path_ok(path)
        || normalized(serde_json::to_value(&decl.generics).map_err(|_| STANDARD)?) != method_params
        || decl.signature
            != signature(
                json!([reference(r.clone(), receiver), free(1)]),
                reference(r, free(2)),
            )
        || decl.src
            != json!({"TraitImpl":{"impl_ref":{"id":owner,"generics":method_ref(json!([]))},
            "trait_ref":used,"item_id":0,"reuses_default":false}})
    {
        return Err(STANDARD.into());
    }
    let mut matching = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|entry| source_id(&entry["def_id"]) == Some(owner));
    let imp = matching.next().ok_or(STANDARD)?;
    let meta: l::ItemMeta =
        serde_json::from_value(imp["item_meta"].clone()).map_err(|_| STANDARD)?;
    if matching.next().is_some()
        || meta.is_local
        || meta.is_extern
        || !index_path(&meta.name, array).is_some_and(path_ok)
        || imp["src"] != "Normal"
        || imp["is_negative"] != false
        || imp["is_unsafe"] != false
        || imp["impl_trait"] != used
        || normalized(imp["generics"].clone()) != params
        || imp["types"] != json!([null])
        || imp["consts"] != json!([])
        || imp["implied_trait_refs"] != json!([])
        || imp["methods"]
            != json!([{"params":parameters(method_regions(),json!([])),
            "skip_binder":{"id":decl.def_id,"generics":method_ref(json!([{"Var":{"Bound":[0,0]}}]))},
            "kind":{"TraitMethod":[index,0]}}])
    {
        return Err(STANDARD.into());
    }
    Ok((decl.def_id, owner))
}

/// Produce the complete original call reference, including both nested proofs.
pub(crate) fn target(
    source: &l::Source,
    entries: &byte_slices::Intrinsics,
    element: &Value,
    extent: &Value,
) -> Result<Value> {
    let mut traits = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some("Index"));
    let index = traits.next().ok_or(STANDARD)?.def_id;
    check_index_trait(source, index)?;
    let mut methods = source.translated.fun_decls.iter().flatten().filter(|decl| {
        matches!(
            entries.get(&decl.def_id),
            Some(Ok(byte_slices::Intrinsic::Index))
        )
    });
    let terminal = &methods.next().ok_or(STANDARD)?.src["TraitImpl"];
    if traits.next().is_some() || methods.next().is_some() {
        return Err(STANDARD.into());
    }
    let trait_id = id(&terminal["trait_ref"]["id"])?;
    let owner = id(&terminal["impl_ref"]["id"])?;
    let (_, slice_owner) = implementation(source, false, index, trait_id)?;
    let (target, _) = implementation(source, true, index, index)?;
    let types = json!([element, uint(), element]);
    let slice = slice(element.clone());
    let proof = binder_value(
        json!({"TraitImpl":{"id":owner,"generics":args(json!([element]))}}),
        trait_id,
        args(json!([uint(), slice, element])),
    );
    let shared = binder_value(
        json!({"TraitImpl":{"id":slice_owner,
        "generics":arguments(json!([]),types.clone(),json!([proof]))}}),
        index,
        args(json!([slice, uint(), element])),
    );
    Ok(json!({"Regular":{"kind":{"Fun":target},"generics":{
        "regions":["Erased"],"types":types,"const_generics":[extent],"trait_refs":[shared]}}}))
}
