use core_ir::{EnumId, FunctionId, Value};
use llbc_emit_js::{aeneas_core, compilation};
use serde_json::{Value as Json, json};
fn fixture() -> Json {
    json!({"version":1,"enums":[{"name":"Source.Filter","discriminants":[1,9,42]}],
        "functions":[{"name":"make","parameters":[],"result":{"enum":0},
            "body":["ret",["enum_literal",0,9]]}]})
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("aeneas",&serde_json::to_vec(source).unwrap(),
        br#"{"roots":["make"],"exports":[{"name":"make","function":0}],"boundary":"checked_rust_scalars"}"#)
}
#[test]
fn explicit_nonordinal_tags_use_the_existing_core_enum_contract() {
    let source = fixture();
    let unit = compile(&source).unwrap();
    assert_eq!(unit.enums()[0].discriminants, vec![1, 9, 42]);
    assert_eq!(
        unit.execute(FunctionId(0), &[], 100),
        Ok(Value::Enum {
            layout: EnumId(0),
            discriminant: 9
        })
    );
    assert!(
        aeneas_core::lower_unit(&serde_json::to_vec(&source).unwrap(), &["make".into()]).is_err()
    );
}
#[test]
fn enum_layout_and_literal_identity_remain_checked_even_when_unused() {
    for bad in [
        json!(["enum_literal", 1, 9]),
        json!(["enum_literal", 0, 2]),
        json!(["enum_literal", 0, -1]),
        json!(["enum_literal", 0, 4294967296u64]),
        json!(["enum_literal", 0, 9, 1]),
    ] {
        let mut source = fixture();
        source["functions"][0]["body"] = json!(["ret", bad]);
        assert!(compile(&source).is_err(), "{source}");
    }
    for tags in [
        json!([]),
        json!([1, 1]),
        json!([4294967296u64]),
        json!([-1]),
    ] {
        let mut source = fixture();
        source["enums"][0]["discriminants"] = tags;
        assert!(compile(&source).is_err(), "{source}");
    }
    let mut source = fixture();
    source["functions"][0]["result"] = json!("bool");
    source["functions"][0]["body"] =
        json!(["bind",{"enum":9},["ret",["enum_literal",9,9]],["ret",["boolean",true]]]);
    assert!(compile(&source).is_err());
}

#[test]
fn aeneas_enum_tag_reads_exact_u32_and_checks_nominal_identity() {
    let mut source = fixture();
    source["enums"][0]["discriminants"] = json!([1, 9, u32::MAX]);
    source["enums"].as_array_mut().unwrap().push(json!({
        "name": "Source.Other", "discriminants": [1, 9, u32::MAX],
    }));
    source["functions"][0]["result"] = json!("u32");
    source["functions"][0]["body"] = json!(["ret", ["enum_tag", 0, ["enum_literal", 0, u32::MAX]]]);
    let unit = compile(&source).unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[], 100),
        Ok(Value::UInt {
            ty: core_ir::UInt::U32,
            value: u64::from(u32::MAX)
        })
    );
    assert!(backend_js::lower_unit(&unit).is_ok());

    source["functions"][0]["body"][1][2][1] = json!(1);
    assert_eq!(
        compile(&source).unwrap_err(),
        "functional enum discriminant nominal type mismatch"
    );
}
