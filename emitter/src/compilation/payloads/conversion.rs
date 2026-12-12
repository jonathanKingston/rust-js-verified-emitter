//! Resolve the declaration, trait and implementation together. A matching
//! spelling, compatible Core layout or set of discriminants is insufficient.
use super::*;

fn index(v: &Value) -> Result<usize> {
    v.as_u64()
        .and_then(|i| i.try_into().ok())
        .ok_or_else(|| "invalid conversion identity".into())
}
fn var(i: usize) -> Value {
    json!({"Untagged":{"TypeVar":{"Free":i}}})
}
pub(super) fn adt(id: usize, types: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(types),"builtin":null}}})
}
fn sig(input: &Value, output: &Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[input],"output":output})
}
pub(super) fn path(meta: &l::ItemMeta, expected: &[&str]) -> bool {
    meta.name.len() == expected.len()
        && meta
            .name
            .iter()
            .zip(expected)
            .all(|(p, n)| matches!(p,l::PathPart::Ident{ident:(name,d)} if name==n && *d==0))
}
fn trait_id(source: &l::Source, name: &str) -> Result<usize> {
    let (prefix, lang, diagnostic) = match name {
        "From" => (vec!["core", "convert", name], Some(name), json!(name)),
        "TryFrom" => (vec!["core", "convert", name], None, json!(name)),
        "Try" => (
            vec!["core", "ops", "try_trait", name],
            Some(name),
            Value::Null,
        ),
        "FromResidual" => (vec!["core", "ops", "try_trait", name], None, json!(name)),
        _ => return Err("unsupported conversion trait".into()),
    };
    let mut found = source.translated.trait_decls.iter().flatten().filter(|d| {
        path(&d.item_meta, &prefix)
            || d.item_meta.lang_item.as_deref() == Some(name)
            || d.item_meta.diagnostic_item == name
    });
    let d = found.next().ok_or("missing conversion trait")?;
    let m = &d.item_meta;
    if found.next().is_some()
        || !path(m, &prefix)
        || m.is_local
        || m.is_extern
        || m.opacity != "Foreign"
        || m.lang_item.as_deref() != lang
        || m.diagnostic_item != diagnostic
        || d.details.get("src") != Some(&json!("Normal"))
        || d.details.get("is_unsafe") != Some(&json!(false))
        || d.details.get("is_auto") != Some(&json!(false))
    {
        return Err("invalid standard conversion trait".into());
    }
    Ok(d.def_id)
}

fn method(source: &l::Source, id: usize, slot: usize, name: &str, signature: &Value) -> Result<()> {
    let decl = source.translated.trait_decls[id]
        .as_ref()
        .ok_or("missing trait")?;
    let method = &decl.details.get("methods").ok_or("missing trait slots")?[slot];
    let data = &method["skip_binder"];
    if method["kind"] != json!({"TraitMethod":[id,slot]})
        || method["params"] != empty_params()
        || data["name"] != name
        || data["signature"] != *signature
        || data.get("default") != Some(&Value::Null)
    {
        return Err("conversion trait method slot or signature mismatch".into());
    }
    Ok(())
}

fn implementation(source: &l::Source, id: usize) -> Result<&Value> {
    source
        .translated
        .trait_impls
        .as_ref()
        .and_then(|t| t.get(id))
        .filter(|entry| {
            entry["src"] == "Normal"
                && entry["is_negative"] == false
                && entry["is_unsafe"] == false
                && entry["item_meta"]["is_extern"] == false
                && entry["item_meta"]["has_errors"] == false
        })
        .ok_or_else(|| "invalid conversion implementation".into())
}

pub(super) fn local(source: &l::Source, entry: &Value) -> Result<usize> {
    let id = index(&entry["def_id"])?;
    let entry = implementation(source, id)?;
    let imp = &entry["impl_trait"];
    let trait_no = index(&imp["id"])?;
    let types = imp["generics"]["types"]
        .as_array()
        .ok_or("missing conversion types")?;
    let (name, method_name, signature, formal, associated) = match types.as_slice() {
        [target, input] => (
            "From",
            "from",
            sig(input, target),
            sig(&var(1), &var(0)),
            json!([]),
        ),
        [target, input, err] => {
            // Keep the existing negative gate for other conversion errors.
            // Numeric tags themselves go through the shared fieldless schema.
            let target_ty: l::Untagged<l::Type> =
                serde_json::from_value(target.clone()).map_err(|_| "invalid TryFrom target")?;
            let l::Type::Adt(target_adt) = target_ty.get() else {
                return Err("TryFrom needs a numeric enum".into());
            };
            if *input != json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
                || !scalar_core::vectors::external_remove::canonical_unit(source, err)
                || !scalar_core::fieldless_enums::Enums::identify(source).select(target_adt)?
            {
                return Err("TryFrom requires u32, an explicit numeric enum and unit error".into());
            }
            let result = l::result_schema::identify(source)?
                .ok_or("TryFrom needs Result")?
                .def_id;
            (
                "TryFrom",
                "try_from",
                sig(input, &adt(result, json!([target, err]))),
                sig(&var(1), &adt(result, json!([var(0), var(2)]))),
                json!([null]),
            )
        }
        _ => return Err("payload refuses unclassified trait implementation or drop".into()),
    };
    if trait_no != trait_id(source, name)?
        || imp["generics"] != args(json!(types))
        || entry["generics"] != empty_params()
        || entry["types"] != associated
        || entry["item_meta"]["opacity"] != "Transparent"
        || entry["item_meta"]["is_local"] != true
    {
        return Err("invalid local conversion implementation".into());
    }
    method(source, trait_no, 0, method_name, &formal)?;
    let fun = index(&entry["methods"][0]["skip_binder"]["id"])?;
    let d = source
        .translated
        .fun_decls
        .get(fun)
        .and_then(Option::as_ref)
        .ok_or("missing local conversion method")?;
    let empty = args(json!([]));
    let owner = json!({"Impl":{"Trait":{"impl_id":id,"impl_trait":{"Untagged":{
        "params":empty_params(),"skip_binder":imp,"kind":"TraitImplBlock"}},"is_negative":false}}});
    let krate = &source.translated.crate_name;
    if entry["methods"]
        != json!([{"params":empty_params(),"skip_binder":{"id":fun,"generics":empty},"kind":{"TraitMethod":[trait_no,0]}}])
        || entry["item_meta"]["name"] != json!([{"Ident":[krate,0]},owner])
        || !matches!(&d.item_meta.name[..],[l::PathPart::Ident{ident:(prefix,x)},l::PathPart::Other(o),l::PathPart::Ident{ident:(suffix,y)}] if prefix==krate && *x==0 && *o==owner && suffix==method_name && *y==0)
        || !d.item_meta.is_local
        || d.item_meta.is_extern
        || d.item_meta.opacity != "Transparent"
        || d.item_meta.lang_item.is_some()
        || !d.item_meta.diagnostic_item.is_null()
        || d.signature != signature
        || serde_json::to_value(&d.generics).ok() != Some(empty_params())
        || d.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":empty},"trait_ref":imp,"item_id":0,"reuses_default":false}})
    {
        return Err("conversion method owner or signature mismatch".into());
    }
    Ok(fun)
}

// Validate a standard method before interpreting its opaque body. Source
// type variables are free in the declaration and bound in the impl path.
fn bind(mut v: Value, level: usize) -> Value {
    match &mut v {
        Value::Object(o) if o.contains_key("TypeVar") => {
            let id = o["TypeVar"]["Free"].clone();
            o.insert("TypeVar".into(), json!({"Bound":[level,id]}));
        }
        Value::Object(o) => {
            for item in o.values_mut() {
                *item = bind(item.take(), level);
            }
        }
        Value::Array(xs) => {
            for item in xs {
                *item = bind(item.take(), level);
            }
        }
        _ => {}
    }
    v
}

fn standard(
    source: &l::Source,
    d: &l::Declaration,
    name: &str,
    result: usize,
    control: usize,
) -> Result<()> {
    let (trait_name, slot, owner, names) = match name {
        "branch" => ("Try", 1, "result", vec!["T", "E"]),
        "from_residual" => ("FromResidual", 0, "result", vec!["T", "E", "F"]),
        "from" => ("From", 0, "convert", vec!["T"]),
        _ => return Err("unsupported opaque method".into()),
    };
    let tr = trait_id(source, trait_name)?;
    let residual = adt(result, json!([{"Untagged":"Never"},var(1)]));
    let input = adt(result, json!([var(0), var(1)]));
    let output = adt(result, json!([var(0), var(2)]));
    let mut params = empty_params();
    params["types"] = json!(
        names
            .iter()
            .enumerate()
            .map(|(i, n)| json!({"index":i,"name":n,"variance":"Unknown"}))
            .collect::<Vec<_>>()
    );
    let mut actual = args(json!((0..names.len()).map(var).collect::<Vec<_>>()));
    let mut formal = sig(&var(1), &var(0));
    let mut associated = json!([]);
    let (types, signature) = match name {
        "branch" => {
            let assoc = |i| {
                json!({"Untagged":{"TraitType":[{"Untagged":{"kind":"SelfId","trait_decl_ref":{
                "id":tr,"generics":args(json!([var(0)]))}}},i,args(json!([]))]}})
            };
            formal = sig(&var(0), &adt(control, json!([assoc(1), assoc(0)])));
            associated=json!([var(0),residual.clone()].into_iter().enumerate().map(|(i,value)|json!({
                "params":empty_params(),"skip_binder":{"value":value,"implied_trait_refs":[]},"kind":{"TraitType":[tr,i]}
            })).collect::<Vec<_>>());
            (
                json!([input]),
                sig(&input, &adt(control, json!([residual, var(0)]))),
            )
        }
        "from_residual" => {
            let from =
                json!({"id":trait_id(source,"From")?,"generics":args(json!([var(2),var(1)]))});
            let span = d
                .generics
                .get("trait_clauses")
                .and_then(|v| v.first())
                .ok_or("missing From clause")?;
            params["trait_clauses"] = json!([{"clause_id":0,"span":span["span"],"origin":"WhereClauseOnImpl",
                "trait_":{"regions":[],"outlives":[],"skip_binder":from}}]);
            actual["trait_refs"] = json!([{"regions":[],"outlives":[],"skip_binder":{"Untagged":{
                "kind":{"Clause":[{"Free":0},{"regions":[]}]},"trait_decl_ref":from}}}]);
            (json!([output, residual]), sig(&residual, &output))
        }
        _ => (json!([var(0), var(0)]), sig(&var(0), &var(0))),
    };
    method(source, tr, slot, name, &formal)?;
    let imp = json!({"id":tr,"generics":args(types)});
    let id = index(&d.src["TraitImpl"]["impl_ref"]["id"])?;
    let entry = implementation(source, id)?;
    let owner_path = json!({"Impl":{"Trait":{"impl_id":id,"impl_trait":{"Untagged":{
        "params":bind(params.clone(),1),"skip_binder":bind(imp.clone(),0),"kind":"TraitImplBlock"}},"is_negative":false}}});
    let m = &d.item_meta;
    let valid_path = matches!(&m.name[..], [l::PathPart::Ident{ident:(krate,x)},l::PathPart::Ident{ident:(module,y)},l::PathPart::Other(o),l::PathPart::Ident{ident:(method,z)}]
        if krate=="core" && module==owner && *o==owner_path && method==name && *x==0 && *y==0 && *z==0);
    if !valid_path
        || m.is_local
        || m.is_extern
        || m.opacity != "Foreign"
        || m.lang_item.is_some()
        || !m.diagnostic_item.is_null()
        || d.body != "Opaque"
        || d.signature != signature
        || serde_json::to_value(&d.generics).ok() != Some(params.clone())
        || entry["item_meta"]["is_local"] != false
        || entry["item_meta"]["opacity"] != "Foreign"
        || entry["item_meta"]["name"]
            != json!([{"Ident":["core",0]},{"Ident":[owner,0]},owner_path])
        || entry["impl_trait"] != imp
        || entry["generics"] != params
        || entry["types"] != associated
        || entry["methods"][slot]
            != json!({"params":empty_params(),"skip_binder":{"id":d.def_id,"generics":actual},"kind":{"TraitMethod":[tr,slot]}})
        || d.src
            != json!({"TraitImpl":{"impl_ref":{"id":id,"generics":actual},"trait_ref":imp,"item_id":slot,"reuses_default":false}})
    {
        return Err(format!(
            "invalid standard {name} declaration, owner or signature"
        ));
    }
    Ok(())
}

pub(super) enum Intrinsic {
    Branch(c::ResultType),
    Residual {
        source: Type,
        result: c::ResultType,
        convert: Option<c::FunctionId>,
    },
}

impl Context<'_> {
    pub(super) fn intrinsic(
        &mut self,
        d: &l::Declaration,
        f: &l::FunctionRef,
    ) -> Result<Intrinsic> {
        let result = self.result.ok_or("opaque call requires Result")?.def_id;
        let name = d
            .item_meta
            .name
            .last()
            .and_then(l::PathPart::ident)
            .ok_or("unknown opaque method")?;
        if !matches!(name, "branch" | "from_residual") {
            return Err("unsupported opaque call in payload unit".into());
        }
        standard(
            self.source,
            d,
            name,
            result,
            super::question::control(self.source)?,
        )?;
        let g = serde_json::to_value(&f.generics).map_err(|e| e.to_string())?;
        let make = |a: &Value, b: &Value| -> Result<l::Adt> {
            Ok(l::Adt {
                id: result,
                builtin: None,
                generics: serde_json::from_value(args(json!([a, b]))).map_err(|e| e.to_string())?,
            })
        };
        let types = g["types"].as_array().ok_or("missing Try call types")?;
        if name == "branch" {
            let [ok, err] = types.as_slice() else {
                return Err("branch arity".into());
            };
            if g != args(json!(types)) {
                return Err("invalid branch generics".into());
            }
            return Ok(Intrinsic::Branch(self.result_type(&make(ok, err)?, 0)?));
        }
        let [ok, src, dst] = types.as_slice() else {
            return Err("residual arity".into());
        };
        let tr = trait_id(self.source, "From")?;
        let witness = &g["trait_refs"][0]["skip_binder"]["Untagged"];
        let id = index(&witness["kind"]["TraitImpl"]["id"])?;
        let entry = implementation(self.source, id)?;
        let mut expected = args(json!(types));
        let mut generics = args(json!([]));
        let convert = if entry["item_meta"]["is_local"] == true {
            let fun = local(self.source, entry)?;
            if entry["impl_trait"] != json!({"id":tr,"generics":args(json!([dst,src]))}) {
                return Err("wrong From implementation for residual".into());
            }
            Some(self.register(fun)?)
        } else {
            if src != dst {
                return Err("nonidentity residual requires local From".into());
            }
            let method = self.function(index(&entry["methods"][0]["skip_binder"]["id"])?)?;
            standard(self.source, method, "from", result, 0)?;
            if method.src["TraitImpl"]["impl_ref"]["id"] != id {
                return Err("wrong identity From owner".into());
            }
            generics = args(json!([src]));
            None
        };
        expected["trait_refs"] = json!([{"regions":[],"outlives":[],"skip_binder":{"Untagged":{
            "kind":{"TraitImpl":{"id":id,"generics":generics}},
            "trait_decl_ref":{"id":tr,"generics":args(json!([dst,src]))}}}}]);
        if g != expected {
            return Err("residual From witness mismatch".into());
        }
        let source = self
            .result_type(&make(ok, src)?, 0)?
            .payload(c::ResultArm::Err);
        let result = self.result_type(&make(ok, dst)?, 0)?;
        Ok(Intrinsic::Residual {
            source,
            result,
            convert,
        })
    }
}
