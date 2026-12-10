use core_ir::{FunctionId, PointerWidth, RecordId, Value, VectorElement};
use llbc_emit_js::compilation;
use serde_json::{json, Value as Json};

fn fixture(element: Json, body: Json) -> Json {
    json!({"version":1,"records":[{"name":"Source.Task","fields":[
        {"name":"title","ty":"string"},{"name":"done","ty":"bool"}]}],
        "functions":[{"name":"empty","parameters":[],"result":{"vector":element},"body":body}]})
}
fn compile(source: &Json, profile: PointerWidth) -> Result<core_ir::CompilationUnit, String> {
    let unit = compilation::compile(
        "aeneas",
        &serde_json::to_vec(source).unwrap(),
        &serde_json::to_vec(
            &json!({"roots":["empty"],"exports":[{"name":"empty","function":0}],
            "boundary":"checked_rust_scalars"}),
        )
        .unwrap(),
    )?;
    // Explicit handbuilt-Core profile controls, not a claim of 32-bit Rust extraction.
    core_ir::CompilationUnit::validate_with_layouts(
        unit.functions().iter().map(|f| f.ir().clone()).collect(),
        unit.exports().to_vec(),
        core_ir::Boundary::CheckedRustScalars,
        profile,
        unit.records().to_vec(),
        unit.enums().to_vec(),
    )
    .map_err(|e| e.to_string())
}
#[test]
fn typed_empty_record_vectors_preserve_the_existing_element_contract() {
    let element = json!({"record":0});
    let source = fixture(element.clone(), json!(["ret", ["vector_empty", element]]));
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = compile(&source, profile).unwrap();
        assert_eq!(unit.records().len(), 1);
        assert_eq!(
            unit.execute(FunctionId(0), &[], 100),
            Ok(Value::vector(VectorElement::Record(RecordId(0)), vec![]))
        );
    }
}
#[test]
fn malformed_or_unsupported_element_witnesses_refuse_even_when_empty() {
    for element in [
        json!("unit"),
        json!("usize"),
        json!("byte_slice"),
        json!({"vector":"u8"}),
        json!({"record":0,"extra":true}),
        json!({"record":9}),
    ] {
        let source = fixture(element.clone(), json!(["ret", ["vector_empty", element]]));
        assert!(compile(&source, PointerWidth::Bits64).is_err(), "{source}");
    }
    let mut source = fixture(json!({"record":0}), json!(["ret", ["vector_empty", "u8"]]));
    assert!(compile(&source, PointerWidth::Bits64).is_err());
    source["functions"][0]["result"] = json!("bool");
    source["functions"][0]["body"] = json!(["bind",{"vector":{"record":9}},
        ["ret",["vector_empty",{"record":9}]],["ret",["boolean",true]]]);
    assert!(compile(&source, PointerWidth::Bits64).is_err());
}
