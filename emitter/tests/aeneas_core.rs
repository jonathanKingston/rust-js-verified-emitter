use core_ir::{ExecutionError, Trap, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn compile(parameters: Json, result: &str, body: Json) -> Result<core_ir::CompilationUnit, String> {
    let doc = json!({"version":1,"functions":[{"name":"renamed","parameters":parameters,"result":result,"body":body}]});
    let manifest = json!({"roots":["renamed"],"exports":[{"name":"compute","function":0}],"boundary":"checked_rust_scalars"});
    compilation::compile(
        "aeneas",
        &serde_json::to_vec(&doc).unwrap(),
        &serde_json::to_vec(&manifest).unwrap(),
    )
}
fn num(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
#[test]
fn parameter_order_arity_boolean_results_and_checked_effects() {
    let unit = compile(
        json!(["bool", "u32", "u32"]),
        "u32",
        json!([
            "branch",
            ["param", 0],
            ["add", ["param", 1], ["param", 2]],
            ["sub", ["param", 2], ["param", 1]]
        ]),
    )
    .unwrap();
    for n in [0, 1, 9, 0x80000000, u32::MAX] {
        for up in [false, true] {
            let expected = if up {
                n.checked_add(1)
                    .map(num)
                    .ok_or(ExecutionError::Trap(Trap::Overflow))
            } else {
                1u32.checked_sub(n)
                    .map(num)
                    .ok_or(ExecutionError::Trap(Trap::Underflow))
            };
            assert_eq!(
                unit.functions()[0].execute(&[Value::Bool(up), num(n), num(1)]),
                expected
            );
        }
    }
    let unit = compile(json!(["u32", "bool"]), "bool", json!(["ret", ["param", 1]])).unwrap();
    assert_eq!(
        unit.functions()[0].execute(&[num(4), Value::Bool(true)]),
        Ok(Value::Bool(true))
    );
    let unit = compile(json!([]), "u32", json!(["ret", ["literal", 42]])).unwrap();
    assert_eq!(unit.functions()[0].execute(&[]), Ok(num(42)));
}
#[test]
fn closed_schema_types_indices_and_unsupported_effects_refuse() {
    for body in [
        json!(["ret", ["param", 9]]),
        json!(["ret", ["boolean", true]]),
        json!(["ret", ["literal", -1]]),
        json!(["ret", ["literal", 4294967296u64]]),
        json!(["ret", ["literal", "1"]]),
        json!(["call", "f"]),
        json!(["bind"]),
        json!(["add_wrapping", ["param", 0], ["param", 0]]),
        json!([
            "branch",
            ["param", 0],
            ["ret", ["param", 0]],
            ["ret", ["param", 0]]
        ]),
    ] {
        assert!(compile(json!(["u32"]), "u32", body).is_err());
    }
    assert!(
        compile(
            json!(["bool"]),
            "u32",
            json!(["add", ["param", 0], ["literal", 1]])
        )
        .is_err()
    );
}
