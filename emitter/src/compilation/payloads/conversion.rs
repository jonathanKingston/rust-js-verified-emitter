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
fn adt(id: usize, types: Value) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":args(types),"builtin":null}}})
}
fn sig(input: &Value, output: &Value) -> Value {
    json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,"inputs":[input],"output":output})
}
fn path(meta: &l::ItemMeta, expected: &[&str]) -> bool {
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

fn implementation<'s>(source: &'s l::Source, id: usize) -> Result<&'s Value> {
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
