use core_ir::{FunctionId, Type, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn u() -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn b() -> Json {
    json!({"Untagged":{"Scalar":"Bool"}})
}
fn a(id: usize) -> Json {
    json!({"Untagged":{"Adt":{"id":id,"builtin":null,"generics":{}}}})
}
fn local(id: usize, ty: Json) -> Json {
    json!({"kind":{"Local":id},"ty":ty})
}
fn field(base: Json, index: usize, ty: Json) -> Json {
    json!({"kind":{"Projection":[base,{"Field":[null,index]}]},"ty":ty})
}
fn stmt(kind: Json) -> Json {
    json!({"kind":kind})
}
fn meta(name: &str) -> Json {
    json!({"name":[{"Ident":["module",0]},{"Ident":[name,0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"attributes":[],"inline":null,"public":true}})
}
fn fixture() -> Json {
    let count = field(field(local(4, a(5)), 0, a(41)), 0, u());
    json!({"charon_version":"0.1.336","translated":{"preset":"Aeneas","target_information":[{"key":"synthetic64","value":{"target_pointer_size":8}}],"global_decls":[],"type_decls":[
     {"def_id":5,"item_meta":meta("Outer"),"generics":{},"kind":{"Struct":[{"name":"inner","ty":a(41)}]}},
     {"def_id":41,"item_meta":meta("Inner"),"generics":{},"kind":{"Struct":[{"name":"count","ty":u()},{"name":"enabled","ty":b()}]}}
    ],"fun_decls":[{"def_id":17,"item_meta":meta("root"),"src":"Normal","generics":{},"signature":{"is_variadic":false,"inputs":[u(),b()],"output":a(5)},"body":{"Structured":{"locals":{"arg_count":2,"locals":[
     {"index":0,"ty":a(5),"name":null},{"index":1,"ty":u(),"name":null},{"index":2,"ty":b(),"name":null},{"index":3,"ty":a(41),"name":null},{"index":4,"ty":a(5),"name":null}
    ]},"body":{"statements":[
     stmt(json!({"Assign":[local(3,a(41)),{"Aggregate":[{"Adt":[{"id":41,"builtin":null,"generics":{}},null,null]},[{"Copy":[local(1,u()),null]},{"Copy":[local(2,b()),null]}]]}]})),
     stmt(json!({"Assign":[local(4,a(5)),{"Aggregate":[{"Adt":[{"id":5,"builtin":null,"generics":{}},null,null]},[{"Move":local(3,a(41))}]]}]})),
     stmt(json!({"Assign":[count.clone(),{"BinaryOp":[{"Add":"Panic"},{"Copy":[count,null]},{"Const":{"Untagged":{"ty":u(),"kind":{"Integer":{"Unsigned":["U32","1"]}}}}}]}]})),
     stmt(json!({"Assign":[local(0,a(5)),{"Use":[{"Move":local(4,a(5))},null]}]})),stmt(json!("Return"))
    ]}}}}]}})
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc",&serde_json::to_vec(source).unwrap(),br#"{"roots":["root"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"}"#)
}
#[test]
fn nested_field_update_uses_nominal_layouts_and_preserves_siblings() {
    let unit = compile(&fixture()).unwrap();
    assert_eq!(unit.records().len(), 2);
    let outer = match unit.functions()[0].ir().result {
        Type::Record(id) => id,
        _ => panic!("record result"),
    };
    let inner = match unit.records()[outer.0].fields[0].ty {
        Type::Record(id) => id,
        _ => panic!("nested record"),
    };
    let value = unit
        .execute(
            FunctionId(0),
            &[
                Value::UInt {
                    ty: UInt::U32,
                    value: 7,
                },
                Value::Bool(true),
            ],
            100,
        )
        .unwrap();
    assert_eq!(
        value,
        Value::record(
            outer,
            vec![Value::record(
                inner,
                vec![
                    Value::UInt {
                        ty: UInt::U32,
                        value: 8
                    },
                    Value::Bool(true)
                ]
            )]
        )
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
}
#[test]
fn malformed_record_metadata_paths_and_unsupported_source_forms_refuse() {
    for mutation in 0..12 {
        let mut source = fixture();
        match mutation {
            0 => source["translated"]["type_decls"][1]["def_id"] = json!(5),
            1 => source["translated"]["type_decls"][1]["item_meta"]["is_local"] = json!(false),
            2 => source["translated"]["type_decls"][1]["generics"] = json!({"types":["T"]}),
            3 => source["translated"]["type_decls"][1]["kind"] = json!({"Enum":[]}),
            4 => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][1]["name"] = json!("count")
            }
            5 => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][0]["name"] =
                    json!("__proto__")
            }
            6 => source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] = a(999),
            7 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [2]["kind"]["Assign"][0] = field(local(4, a(5)), 99, u())
            }
            8 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [2]["kind"]["Assign"][0] = field(field(local(4, a(5)), 0, a(41)), 0, b())
            }
            9 => {
                source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [3]["kind"]["Assign"][1] = json!({"Use":[{"Copy":[local(4,a(5)),null]},null]})
            }
            10 => source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] = a(5),
            _ => {
                source["translated"]["type_decls"][1]["kind"]["Struct"][0]["ty"] =
                    json!({"Untagged":{"Ref":[null,a(5),"Mut"]}})
            }
        }
        assert!(compile(&source).is_err(), "accepted mutation {mutation}");
    }
}

#[test]
fn record_trait_metadata_is_not_erased_even_for_a_return_only_root() {
    let mut source = fixture();
    let mut method = source["translated"]["fun_decls"][0].clone();
    method["def_id"] = json!(99);
    method["src"] = json!({"TraitImpl":{"trait_ref":{"id":7,"generics":{"types":[a(41)]}},"reuses_default":false}});
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(method);
    assert!(
        compile(&source)
            .unwrap_err()
            .contains("trait implementations on admitted records")
    );
}

#[test]
fn reserved_property_names_do_not_use_binding_name_admission() {
    let mut source = fixture();
    source["translated"]["type_decls"][1]["kind"]["Struct"][0]["name"] = json!("type");
    source["translated"]["type_decls"][1]["kind"]["Struct"][1]["name"] = json!("default");
    let unit = compile(&source).unwrap();
    assert!(backend_js::lower_unit(&unit).is_ok());
    assert!(
        llbc_emit_js::declarations::emit(&unit)
            .unwrap()
            .contains("\"type\": number")
    );
}
