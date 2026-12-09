//! Recorded source extraction fixtures; fresh cohorts live in tools/llbc_storage*.
use core_ir::{FunctionId, Operation, Type, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn fixture(name: &str) -> Json {
    serde_json::from_str(match name {
        "counter" => include_str!("fixtures/storage-plan/counter.json"),
        _ => include_str!("fixtures/storage-plan/reference-storage.json"),
    })
    .unwrap()
}
fn compile(source: &Json, root: &str) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc",&serde_json::to_vec(source).unwrap(),&serde_json::to_vec(&json!({"roots":[root],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"})).unwrap())
}
fn u(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
#[test]
fn recorded_local_borrow_and_inherent_receiver_use_one_stable_handle() {
    for (name, root) in [("reference", "local_call"), ("counter", "update_mut")] {
        let unit = compile(&fixture(name), root).unwrap();
        let body = unit.functions()[0].ir();
        assert_eq!(
            body.blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .filter(|i| matches!(i.operation, Operation::RecordAllocate { .. }))
                .count(),
            1
        );
        assert!(
            body.blocks
                .iter()
                .flat_map(|b| &b.instructions)
                .any(|i| matches!(i.operation, Operation::RecordRead { .. }))
        );
        for n in [0, 1, 9, 10, u32::MAX] {
            let args = if name == "counter" {
                vec![u(n), Value::Bool(true)]
            } else {
                vec![u(n)]
            };
            let actual = unit.execute(FunctionId(0), &args, 1000);
            if name != "counter" && n == u32::MAX {
                assert!(actual.is_err());
            } else {
                assert_eq!(
                    actual.unwrap(),
                    u(if name == "counter" && n >= 10 {
                        n
                    } else {
                        n + 1
                    })
                );
            }
        }
        assert!(!backend_js::lower_unit(&unit).unwrap().source().is_empty());
    }
}
#[test]
fn public_record_references_remain_refused() {
    for root in [
        "increment",
        "observe",
        "write_then_check",
        "observe_then_write",
        "nested_call",
        "distinct_arguments",
    ] {
        assert!(compile(&fixture("reference"), root).is_err(), "{root}");
    }
}
#[test]
fn malformed_storage_and_destructor_metadata_never_fall_back_to_values() {
    for mutation in 0..5 {
        let mut s = fixture("reference");
        let f = s["translated"]["fun_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|f| f["def_id"] == 22)
            .unwrap();
        match mutation {
            0=>{let seq=f["body"]["Structured"]["body"]["statements"].as_array_mut().unwrap();let borrow=seq.iter_mut().find_map(|s|s.get_mut("kind")?.get_mut("Assign")?.get_mut(1)?.get_mut("Ref")).unwrap();borrow.as_object_mut().unwrap().remove("ptr_metadata");},
            1=>f["signature"]["is_unsafe"]=json!(true),
            2=>f["body"]["Structured"]["body"]["statements"].as_array_mut().unwrap().insert(0,json!({"kind":{"Drop":{"place":{"kind":{"Local":2},"ty":{"Untagged":{"Adt":{"id":6,"builtin":null,"generics":{}}}}}}}})),
            3=>s["translated"]["fun_decls"].as_array_mut().unwrap().push(json!({"def_id":999,"item_meta":{"name":[{"Ident":["fixture",0]},{"Ident":["unknown",0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"public":false}},"generics":{},"signature":{},"src":{"UnknownTrait":{}},"body":{}})),
            _=>s["translated"]["fun_decls"].as_array_mut().unwrap().push(json!({"def_id":999,"item_meta":{"name":[{"Ident":["fixture",0]},{"Ident":["destructor",0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"public":false}},"generics":{},"signature":{},"src":{"TraitImpl":{"trait_ref":{"id":123,"generics":{"types":[{"Untagged":{"Adt":{"id":6,"builtin":null,"generics":{}}}}]}},"reuses_default":false}},"body":{}})),
        }
        assert!(compile(&s, "local_call").is_err(), "mutation {mutation}");
    }
}
#[test]
fn unrelated_pure_root_remains_byte_identical() {
    let source = fixture("counter");
    let single = compile(&source, "update_count").unwrap();
    let actual = backend_js::lower_unit(&single).unwrap();
    let mut stripped = source.clone();
    stripped["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .retain(|f| f["def_id"] == 20);
    let control = backend_js::lower_unit(&compile(&stripped, "update_count").unwrap()).unwrap();
    assert_eq!(actual.source(), control.source());
    assert!(single.functions().iter().all(|f| {
        f.ir()
            .parameters
            .iter()
            .all(|t| !matches!(t, Type::RecordRef { .. }))
    }));
}
#[test]
fn complete_trait_table_refuses_unknown_or_potentially_applicable_types() {
    for mutation in 0..8 {
        let mut source = fixture("reference");
        match mutation {
            0 => {
                source["translated"]
                    .as_object_mut()
                    .unwrap()
                    .remove("trait_impls");
            }
            1 => source["translated"]["trait_impls"] = Json::Null,
            2 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][0] =
                    json!({"Untagged":{"TypeVar":{"Free":0}}})
            }
            3 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][0] =
                    json!({"Untagged":{"UnknownSelf":0}})
            }
            4 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][1] =
                    json!({"Untagged":{"TypeVar":{"Opaque":0}}})
            }
            5 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][0] =
                    json!({"Untagged":{"Adt":{"id":6,"builtin":null,"generics":{}}}});
                source["translated"]["trait_impls"][0]["methods"] = json!([]);
            }
            6 => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][0] =
                    json!({"Untagged":{"Adt":{"id":99999,"builtin":null,"generics":{}}}})
            }
            _ => {
                source["translated"]["trait_impls"][0]["impl_trait"]["generics"]["types"][1] =
                    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"unknown"}}}})
            }
        }
        assert!(
            compile(&source, "local_call").is_err(),
            "trait mutation {mutation}"
        );
        // Unrelated pure roots do not gain this new metadata requirement.
        let mut counter = fixture("counter");
        counter["translated"]["trait_impls"] = source["translated"]
            .get("trait_impls")
            .cloned()
            .unwrap_or(Json::Null);
        assert!(compile(&counter, "update_count").is_ok());
    }
}
