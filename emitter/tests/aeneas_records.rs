use core_ir::{ExecutionError, FunctionId, RecordId, Trap, UInt, Value};
use llbc_emit_js::{aeneas_core, compilation};
use serde_json::{Value as Json, json};
fn fixture() -> Json {
    json!({"version":1,"records":[
        {"name":"Source.Pair","fields":[{"name":"before","ty":{"record":1}},{"name":"after","ty":{"record":1}}]},
        {"name":"Source.Counter","fields":[{"name":"count","ty":"u32"},{"name":"default","ty":"bool"}]}
    ],"functions":[
        {"name":"make","parameters":["u32","bool"],"result":{"record":0},"body":
          ["bind",{"record":1},["call","advance",[["record",1,[["param",0],["param",1]]]]],
            ["ret",["record",0,[["record",1,[["param",0],["param",1]]],["local",0]]]]]},
        {"name":"advance","parameters":[{"record":1}],"result":{"record":1},"body":
          ["bind","u32",["add",["field",1,0,["param",0]],["literal",1]],
            ["ret",["record",1,[["local",0],["field",1,1,["param",0]]]]]]}
    ]})
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("aeneas", &serde_json::to_vec(source).unwrap(),
      br#"{"roots":["make"],"exports":[{"name":"make","function":0}],"boundary":"checked_rust_scalars"}"#)
}
fn uint(value: u64) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value,
    }
}
#[test]
fn nominal_nested_records_and_private_record_calls_share_the_backend() {
    let source = fixture();
    let unit = compile(&source).unwrap();
    assert_eq!(unit.records().len(), 2);
    assert_eq!(
        unit.execute(FunctionId(0), &[uint(7), Value::Bool(true)], 100),
        Ok(Value::record(
            RecordId(0),
            vec![
                Value::record(RecordId(1), vec![uint(7), Value::Bool(true)]),
                Value::record(RecordId(1), vec![uint(8), Value::Bool(true)])
            ]
        ))
    );
    assert_eq!(
        unit.execute(
            FunctionId(0),
            &[uint(u32::MAX.into()), Value::Bool(false)],
            100
        ),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
    assert!(
        llbc_emit_js::declarations::emit(&unit)
            .unwrap()
            .contains("\"default\": boolean")
    );
    assert!(aeneas_core::lower(&serde_json::to_vec(&source).unwrap(), &["make".into()]).is_err());
    assert!(
        aeneas_core::lower_unit(&serde_json::to_vec(&source).unwrap(), &["make".into()]).is_err()
    );
}
#[test]
fn malformed_layouts_and_nominal_projections_refuse() {
    for mutation in 0..15 {
        let mut source = fixture();
        match mutation {
            0 => source["records"][1]["name"] = json!("Source.Pair"),
            1 => source["records"][1]["fields"][1]["name"] = json!("count"),
            2 => source["records"][1]["fields"][0]["ty"] = json!({"record":0}),
            3 => source["records"][0]["fields"][0]["ty"] = json!({"record":99}),
            4 => source["records"][1]["fields"][1]["ty"] = json!("unit"),
            5 => source["records"][1]["fields"][1]["name"] = json!("__proto__"),
            6 => source["records"][1]["fields"][1]["name"] = json!("x;evil()"),
            7 => source["functions"][1]["body"][2][1][1] = json!(0),
            8 => source["functions"][1]["body"][2][1][2] = json!(9),
            9 => source["functions"][0]["body"][3][1][2][0] = json!(["record", 1, []]),
            10 => {
                source["functions"][0]["body"][3][1][2][0] =
                    json!(["record", 1, [["param", 1], ["param", 0]]])
            }
            11 => source["functions"][0]["result"] = json!({"record":99}),
            12 => source["functions"][0]["result"] = json!({"record":0,"forged":true}),
            13 => source["records"][1]["fields"][1]["ty"] = json!({"record":1,"forged":true}),
            _ => source["functions"][1]["parameters"][0] = json!({"record":99}),
        }
        assert!(compile(&source).is_err(), "mutation {mutation}");
    }
}
