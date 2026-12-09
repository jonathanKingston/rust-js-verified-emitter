//! Prepared structural-module tests; not compiled source admission/proof evidence.
#[allow(dead_code)]
#[path = "../src/llbc.rs"]
mod llbc;
#[allow(dead_code)]
#[path = "../src/llbc_array_plan.rs"]
mod llbc_array_plan;
use core_ir::UInt;
use serde_json::{Value, json};
fn schema() -> Value {
    serde_json::from_str(include_str!("fixtures/llbc-array-schema.json")).unwrap()
}
fn plan(value: &Value) -> Result<llbc_array_plan::FunctionPlan, String> {
    let source: llbc::Source = serde_json::from_value(value.clone()).map_err(|e| e.to_string())?;
    let decl = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.is_local)
        .unwrap();
    llbc_array_plan::function_plan(&source, decl, source.translated.pointer_width()?)?
        .ok_or("expected array plan".into())
}
fn caller(value: &mut Value) -> &mut Value {
    value["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|d| d["item_meta"]["is_local"] == true)
        .unwrap()
}
fn statements(value: &mut Value) -> &mut Vec<Value> {
    caller(value)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}
fn call(value: &mut Value) -> &mut Value {
    &mut statements(value)
        .iter_mut()
        .find(|s| s["kind"].get("Call").is_some())
        .unwrap()["kind"]["Call"]
}
fn aggregate(value: &mut Value) -> &mut Value {
    &mut statements(value)
        .iter_mut()
        .find(|s| s["kind"]["Assign"][1].get("Aggregate").is_some())
        .unwrap()["kind"]["Assign"][1]["Aggregate"]
}
fn replace(value: &mut Value, from: &str, to: &str) {
    match value {
        Value::String(s) if s == from => *s = to.into(),
        Value::Array(a) => {
            for v in a {
                replace(v, from, to)
            }
        }
        Value::Object(o) => {
            for v in o.values_mut() {
                replace(v, from, to)
            }
        }
        _ => {}
    }
}
#[test]
fn retained_standard_read_plan_uses_metadata_not_root_or_function_id() {
    let mut value = schema();
    let p = plan(&value).unwrap();
    assert_eq!(
        p.arrays[&2],
        llbc_array_plan::ArrayShape {
            element: UInt::U32,
            length: 2
        }
    );
    assert_eq!(p.reads[&6].destination, 0);
    assert_eq!(p.reads[&6].borrow, 5);
    caller(&mut value)["item_meta"]["name"] =
        json!([{"Ident":["arbitrary_crate",0]},{"Ident":["arbitrary_name",0]}]);
    value["translated"]["fun_decls"][4]["def_id"] = json!(104);
    value["translated"]["trait_impls"][0]["methods"][0]["skip_binder"]["id"] = json!(104);
    call(&mut value)["call"]["func"]["Regular"]["kind"]["Fun"] = json!(104);
    assert_eq!(plan(&value).unwrap().reads[&6].callee, 104);
}
#[test]
fn width_length_and_profile_mutations_generalize_the_structural_shape() {
    for bits in [4, 8] {
        let mut value = schema();
        replace(&mut value, "U32", "U8");
        for n in value["translated"]["target_information"]
            .as_array_mut()
            .unwrap()
        {
            n["value"]["target_pointer_size"] = json!(bits);
        }
        // Change every concrete usize length occurrence from2 to4, then add
        // two operands. This is a synthetic metadata mutation, not extraction.
        fn length4(v: &mut Value) {
            match v {
                Value::Object(o) => {
                    if o.get("Unsigned") == Some(&json!(["Usize", "2"])) {
                        o.insert("Unsigned".into(), json!(["Usize", "4"]));
                    } else {
                        for x in o.values_mut() {
                            length4(x)
                        }
                    }
                }
                Value::Array(a) => {
                    for x in a {
                        length4(x)
                    }
                }
                _ => {}
            }
        }
        length4(&mut value);
        let values = aggregate(&mut value)[1].as_array_mut().unwrap();
        let extra = values.clone();
        values.extend(extra);
        let p = plan(&value).unwrap();
        assert_eq!(
            p.arrays[&2],
            llbc_array_plan::ArrayShape {
                element: UInt::U8,
                length: 4
            }
        );
    }
}
#[test]
fn exact_array_metadata_counts_and_ranges_are_required() {
    for mutation in 0..7 {
        let mut value = schema();
        match mutation {
            0 => {
                aggregate(&mut value)[0]["Array"][1]["Untagged"]["ty"]["Untagged"]["Scalar"]["Integer"]
                    ["Unsigned"] = json!("U32")
            }
            1 => aggregate(&mut value)[0]["Array"][2] = json!(true),
            2 => {
                aggregate(&mut value)[1].as_array_mut().unwrap().pop();
            }
            3 => {
                aggregate(&mut value)[0]["Array"][1]["Untagged"]["kind"] = json!({"Var":{"Free":0}})
            }
            4 => {
                replace(&mut value, "U32", "U8");
                aggregate(&mut value)[1][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"] =
                    json!(["U8", "256"]);
            }
            5 => {
                aggregate(&mut value)[0]["Array"][1]["Untagged"]["kind"]["Integer"]["Unsigned"] =
                    json!(["Usize", "4294967296"])
            }
            _ => {
                aggregate(&mut value)[0]["Array"][0]["Untagged"]["Scalar"]["Integer"]["Unsigned"] =
                    json!("Usize")
            }
        }
        assert!(plan(&value).is_err(), "mutation{mutation}");
    }
}
#[test]
fn builtin_identity_witnesses_signature_and_unwind_cannot_be_relaxed() {
    for mutation in 0..12 {
        let mut value = schema();
        match mutation {
            0 => {
                value["translated"]
                    .as_object_mut()
                    .unwrap()
                    .remove("trait_impls");
            }
            1 => value["translated"]["trait_impls"] = json!([]),
            2 => value["translated"]["trait_impls"][0]["item_meta"]["is_local"] = json!(true),
            3 => value["translated"]["fun_decls"][4]["signature"]["is_unsafe"] = json!(true),
            4 => {
                value["translated"]["fun_decls"][4]["src"]["TraitImpl"]["impl_ref"]["generics"]["types"] =
                    json!([])
            }
            5 => {
                value["translated"]["trait_impls"][0]["methods"][0]["skip_binder"]["id"] =
                    json!(999)
            }
            6 => call(&mut value)["on_unwind"]["statements"] = json!([]),
            7 => call(&mut value)["call"]["func"]["Regular"]["generics"]["trait_refs"] = json!([]),
            8 => value["translated"]["trait_decls"][0]["item_meta"]["lang_item"] = json!(null),
            9 => value["translated"]["trait_impls"][4]["is_unsafe"] = json!(false),
            10 => {
                let duplicate = value["translated"]["trait_impls"][0].clone();
                value["translated"]["trait_impls"]
                    .as_array_mut()
                    .unwrap()
                    .push(duplicate);
            }
            _ => {
                value["translated"]["fun_decls"][4]["generics"]["const_generics"][0]["index"] =
                    json!(1)
            }
        }
        assert!(plan(&value).is_err(), "mutation{mutation}");
    }
}
#[test]
fn loans_cannot_mutate_escape_alias_or_delay_the_checked_read() {
    for mutation in 0..7 {
        let mut value = schema();
        let stmts = statements(&mut value);
        match mutation {
            0 => stmts[10]["kind"]["Assign"][1]["Ref"]["kind"] = json!("Mut"),
            1 => stmts[10]["kind"]["Assign"][1]["Ref"]["ptr_metadata"] = json!(null),
            2 => {
                let extra = stmts[13].clone();
                stmts.insert(14, extra);
            }
            3 => {
                stmts.remove(13);
            }
            4 => {
                let extra = stmts[6].clone();
                stmts.insert(13, extra);
            }
            5 => {
                let extra = stmts[2].clone();
                stmts.insert(3, extra);
            }
            _ => stmts.insert(11, json!({"kind":{"StorageDead":2}})),
        }
        assert!(plan(&value).is_err(), "mutation{mutation}");
    }
}
#[test]
fn structural_planning_does_not_claim_initializedness_or_ignore_dead_code() {
    let mut value = schema();
    statements(&mut value).remove(2);
    assert!(
        plan(&value).is_ok(),
        "real lowering must still reject the missing definition"
    );
    let mut value = schema();
    statements(&mut value).push(json!({"kind":{"Loop":{"statements":[]}}}));
    assert!(plan(&value).is_err());
}
#[test]
fn ephemeral_storage_invalidation_and_reuse_are_rejected() {
    // Position11 is after the borrow;13 is after the checked call.
    for (position, id) in [(11, 2), (11, 5), (13, 2), (13, 6)] {
        for marker in ["StorageLive", "StorageDead"] {
            let mut value = schema();
            let mut kind = serde_json::Map::new();
            kind.insert(marker.into(), json!(id));
            statements(&mut value).insert(position, json!({"kind":kind}));
            assert!(plan(&value).is_err(), "{marker}({id}) at{position}");
        }
    }
    // Reinitializing a consumed loan does not grant it a second use.
    let mut value = schema();
    let repeated = statements(&mut value)[10..14].to_vec();
    statements(&mut value).splice(14..14, repeated);
    assert!(plan(&value).is_err());
    // Even an unused reference slot must fit the one-borrow/one-read policy.
    let mut value = schema();
    let locals = caller(&mut value)["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    let mut extra = locals.iter().find(|l| l["index"] == 6).unwrap().clone();
    extra["index"] = json!(99);
    locals.push(extra);
    assert!(plan(&value).is_err());
}

#[test]
fn consumed_receiver_storage_does_not_invalidate_the_captured_read() {
    let mut value = schema();
    statements(&mut value).insert(13, json!({"kind":{"StorageDead":5}}));
    assert!(plan(&value).is_ok());
}

#[test]
fn dead_unknown_storage_markers_refuse_before_cfg_filtering() {
    for marker in ["StorageLive", "StorageDead"] {
        let mut value = schema();
        let mut kind = serde_json::Map::new();
        kind.insert(marker.into(), json!(999));
        statements(&mut value).push(json!({"kind":kind}));
        assert!(plan(&value).is_err(), "dead{marker}");
    }
}

#[test]
fn ordinary_scalar_writes_to_read_destination_remain_in_original_preflight() {
    let mut value = schema();
    let mut write = statements(&mut value)[13].clone();
    let scalar_type = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let scalar_value = json!({"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","9"]}},"ty":scalar_type}}});
    write["kind"]["Assign"][1] = json!({"Use":[scalar_value,null]});
    let end = statements(&mut value).len() - 1;
    statements(&mut value).insert(end, write);
    let source: llbc::Source = serde_json::from_value(value).unwrap();
    let decl = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.is_local)
        .unwrap();
    let p =
        llbc_array_plan::function_plan(&source, decl, source.translated.pointer_width().unwrap())
            .unwrap()
            .unwrap();
    let llbc::Body::Structured(body) = serde_json::from_value(decl.body.clone()).unwrap() else {
        unreachable!()
    };
    assert!(!p.owns_statement(&body.body.statements[end]));
}

#[test]
fn selected_trait_ids_cannot_be_duplicated_under_another_path() {
    let mut value = schema();
    let mut duplicate = value["translated"]["trait_decls"][0].clone();
    duplicate["item_meta"]["name"] = json!([{"Ident":["unrelated",0]}]);
    duplicate["item_meta"]["lang_item"] = json!(null);
    value["translated"]["trait_decls"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    assert!(plan(&value).is_err());
}
#[test]
fn array_caller_requires_explicit_safe_nonvariadic_rust_abi() {
    for mutation in 0..5 {
        let mut value = schema();
        let signature = &mut caller(&mut value)["signature"];
        match mutation {
            0 => {
                signature.as_object_mut().unwrap().remove("is_unsafe");
            }
            1 => signature["is_unsafe"] = json!(true),
            2 => {
                signature.as_object_mut().unwrap().remove("abi");
            }
            3 => signature["abi"] = json!("C"),
            _ => signature["is_variadic"] = json!(true),
        }
        assert!(plan(&value).is_err(), "ABI mutation {mutation}");
    }
}
