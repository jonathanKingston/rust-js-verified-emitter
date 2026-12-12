//! The LLBC operand carries a built-in Copy proof with a Clone parent. Both
//! must name the same function pointer, including its bound state region.
use super::{Result, Value, json, l};

fn standard_trait(source: &l::Source, module: &str, name: &str) -> Result<l::Id> {
    let mut matches = source
        .translated
        .trait_decls
        .iter()
        .flatten()
        .filter(|d| d.item_meta.lang_item.as_deref() == Some(name));
    let wrong = "invalid standard callback Copy/Clone identity";
    let (Some(decl), None) = (matches.next(), matches.next()) else {
        return Err(wrong.into());
    };
    let meta = &decl.item_meta;
    if meta.is_local || meta.is_extern || meta.diagnostic_item != name
        || meta.opacity != "Foreign" || meta.name.len() != 3
        || !meta.name.iter().zip(["core", module, name]).all(|(part, expected)| {
            matches!(part, l::PathPart::Ident { ident:(n, d) } if n == expected && *d == 0)
        })
        || decl.details.get("src") != Some(&json!("Normal"))
        || decl.details.get("is_unsafe") != Some(&json!(false))
        || decl.details.get("is_auto") != Some(&json!(false))
        || source.translated.trait_decls.iter().flatten().filter(|d| d.def_id == decl.def_id).count() != 1
    {
        return Err(wrong.into());
    }
    Ok(decl.def_id)
}

pub(super) fn checked_use(source: &l::Source, input: l::Id, pointer: &Value) -> Result<Value> {
    let reference = |name, id, parents| {
        json!({"Untagged":{
            "kind":{"BuiltinOrAuto":{"builtin_data":name,"parent_trait_refs":parents,"types":[],"vtable":null}},
            "trait_decl_ref":{"id":id,"generics":{"regions":[],"types":[pointer],"const_generics":[],"trait_refs":[]}}
        }})
    };
    let clone = reference(
        "Clone",
        standard_trait(source, "clone", "Clone")?,
        json!([]),
    );
    let parent = json!({"regions":[],"outlives":[],"skip_binder":clone});
    let copy = reference(
        "Copy",
        standard_trait(source, "marker", "Copy")?,
        json!([parent]),
    );
    Ok(json!({"Use":[{"Copy":[{"kind":{"Local":input},"ty":pointer},copy]},"Yes"]}))
}
