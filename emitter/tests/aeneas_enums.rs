use core_ir::{EnumId, FunctionId, Value};
use llbc_emit_js::{aeneas_core, compilation};
use serde_json::{json, Value as Json};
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
