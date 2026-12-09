use core_ir::{FunctionId, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn uint() -> Json {
    json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}})
}
fn place(id: usize) -> Json {
    json!({"kind":{"Local":id},"ty":uint()})
}
fn statement(kind: Json) -> Json {
    json!({"kind":kind})
}
fn function(id: usize, name: &str, statements: Vec<Json>) -> Json {
    json!({"def_id":id,"item_meta":{"name":[{"Ident":["sample",0]},{"Ident":[name,0]}],"is_local":true,"is_extern":false,"lang_item":null,"attr_info":{"attributes":[],"inline":null,"public":true}},"generics":{},"src":"Normal","signature":{"is_variadic":false,"inputs":[uint()],"output":uint()},"body":{"Structured":{"locals":{"arg_count":1,"locals":[{"index":0,"name":null,"ty":uint()},{"index":1,"name":null,"ty":uint()}]},"body":{"statements":statements}}}})
}
fn call(id: usize) -> Json {
    statement(
        json!({"Call":{"call":{"func":{"Regular":{"kind":{"Fun":id},"generics":{}}},"args":[{"Copy":[place(1),null]}]},"dest":place(0),"on_unwind":{"statements":[statement(json!("UnwindResume"))]}}}),
    )
}
fn fixture() -> Json {
    json!({"charon_version":"0.1.336","translated":{"preset":"Aeneas","target_information":[{"key":"synthetic64","value":{"target_pointer_size":8}}],"fun_decls":[
        function(41,"root",vec![call(3),statement(json!("Return"))]),
        function(3,"helper",vec![statement(json!({"Assign":[place(0),{"Use":[{"Copy":[place(1),null]},null]}]})),statement(json!("Return"))])
    ],"type_decls":[],"global_decls":[]}})
}
fn compile(
    source: &Json,
    roots: &[&str],
    export: usize,
) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc", &serde_json::to_vec(source).unwrap(), &serde_json::to_vec(&json!({"roots":roots,"exports":[{"name":"run","function":export}],"boundary":"checked_rust_scalars"})).unwrap())
}
#[test]
fn sparse_declaration_ids_are_linked_without_exposing_dependencies() {
    let source = fixture();
    let unit = compile(&source, &["root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 2);
    assert_eq!(unit.exports().len(), 1);
    let n = Value::UInt {
        ty: UInt::U32,
        value: 4294967295,
    };
    assert_eq!(
        unit.execute(FunctionId(0), std::slice::from_ref(&n), 100),
        Ok(n.clone())
    );
    // Selected roots always precede discovered dependencies, in manifest order.
    let unit = compile(&source, &["helper", "root"], 1).unwrap();
    assert_eq!(unit.functions().len(), 2);
    assert_eq!(
        unit.execute(FunctionId(1), std::slice::from_ref(&n), 100),
        Ok(n.clone())
    );
    assert!(
        compile(&source, &["root"], 1)
            .unwrap_err()
            .contains("selected root")
    );
    let generated = backend_js::lower_unit(&unit).unwrap();
    assert!(generated.source().contains("run"));
}
#[test]
fn self_calls_are_discovered_once_and_keep_the_explicit_fuel_policy() {
    let mut source = fixture();
    source["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"][0] = call(41);
    let unit = compile(&source, &["root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 1);
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[Value::UInt {
                ty: UInt::U32,
                value: 0
            }],
            5000
        ),
        Err(core_ir::ExecutionError::StepLimit)
    );
}
#[test]
fn forged_identity_signatures_effects_and_external_dependencies_refuse() {
    for mutation in 0..14 {
        let mut s = fixture();
        match mutation {
            0 => s["translated"]["fun_decls"][1]["def_id"] = json!(41),
            1 => s["translated"]["fun_decls"][1]["item_meta"]["is_local"] = json!(false),
            2 => s["translated"]["fun_decls"][1]["item_meta"]["is_extern"] = json!(true),
            3 => s["translated"]["fun_decls"][1]["generics"] = json!({"types":["T"]}),
            4 => s["translated"]["fun_decls"][1]["signature"]["inputs"] = json!([]),
            5 => {
                s["translated"]["fun_decls"][1]["signature"]["output"] =
                    json!({"Untagged":{"Scalar":"Bool"}})
            }
            6 => s["translated"]["fun_decls"][1]["src"] = json!("TraitImpl"),
            n => {
                let c = &mut s["translated"]["fun_decls"][0]["body"]["Structured"]["body"]["statements"]
                    [0]["kind"]["Call"];
                match n {
                    7 => c["call"]["func"]["Regular"]["kind"]["Fun"] = json!(999),
                    8 => c["on_unwind"]["statements"] = json!([]),
                    9 => {
                        c["on_unwind"]["statements"] = json!([
                            statement(
                                json!({"Assign":[place(0),{"Use":[{"Copy":[place(1),null]},null]}]})
                            ),
                            statement(json!("UnwindResume"))
                        ])
                    }
                    10 => c["call"]["func"]["Regular"]["generics"] = json!({"types":["T"]}),
                    12 => c["call"]["args"] = json!([]),
                    13 => c["dest"] = place(99),
                    _ => {
                        c["on_unwind"]["statements"] = json!([
                            statement(json!({"StorageDead":99})),
                            statement(json!("UnwindResume"))
                        ])
                    }
                }
            }
        }
        assert!(
            compile(&s, &["root"], 0).is_err(),
            "accepted mutation {mutation}"
        );
    }
}

#[test]
fn reachable_function_budget_counts_each_dependency_once() {
    let mut source = fixture();
    let identity = source["translated"]["fun_decls"][1].clone();
    let mut declarations = Vec::new();
    for i in 0..256 {
        let id = 1000 + i;
        let mut declaration = if i == 255 {
            identity.clone()
        } else {
            function(
                id,
                &format!("f_{i}"),
                vec![call(id + 1), statement(json!("Return"))],
            )
        };
        declaration["def_id"] = json!(id);
        declarations.push(declaration);
    }
    source["translated"]["fun_decls"] = json!(declarations);
    let unit = compile(&source, &["f_0"], 0).unwrap();
    assert_eq!(unit.functions().len(), 256);
    let n = Value::UInt {
        ty: UInt::U32,
        value: 7,
    };
    assert_eq!(
        unit.execute(FunctionId(0), std::slice::from_ref(&n), 2000),
        Ok(n.clone())
    );
    let mut extra = identity;
    extra["def_id"] = json!(1256);
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .push(extra);
    // Unselected bodies do not count against the reachable graph's budget.
    assert!(compile(&source, &["f_0"], 0).is_ok());
    source["translated"]["fun_decls"][255] =
        function(1255, "tail", vec![call(1256), statement(json!("Return"))]);
    assert!(
        compile(&source, &["f_0"], 0)
            .unwrap_err()
            .contains("function budget")
    );
}
