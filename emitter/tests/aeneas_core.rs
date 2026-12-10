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

#[test]
fn checked_bindings_preserve_error_order_and_lexical_values() {
    let unit = compile(
        json!(["u32", "u32"]),
        "u32",
        json!([
            "bind",
            "u32",
            ["add", ["param", 0], ["literal", 1]],
            [
                "bind",
                "u32",
                ["sub", ["param", 1], ["literal", 1]],
                ["add", ["local", 0], ["local", 1]]
            ]
        ]),
    )
    .unwrap();
    let f = &unit.functions()[0];
    assert_eq!(f.execute(&[num(4), num(3)]), Ok(num(7)));
    assert_eq!(
        f.execute(&[num(u32::MAX), num(0)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert_eq!(
        f.execute(&[num(0), num(0)]),
        Err(ExecutionError::Trap(Trap::Underflow))
    );
    assert_eq!(f.execute(&[num(0), num(u32::MAX)]), Ok(num(u32::MAX)));
}
#[test]
fn branch_results_share_one_continuation_and_keep_captured_parameters() {
    let unit = compile(
        json!(["u32", "u32", "bool"]),
        "u32",
        json!([
            "bind",
            "u32",
            [
                "branch",
                ["param", 2],
                ["add", ["param", 0], ["param", 1]],
                ["sub", ["param", 0], ["param", 1]]
            ],
            [
                "bind",
                "u32",
                ["add", ["local", 0], ["literal", 2]],
                ["sub", ["local", 1], ["param", 1]]
            ]
        ]),
    )
    .unwrap();
    let f = &unit.functions()[0];
    assert_eq!(
        f.execute(&[num(10), num(3), Value::Bool(true)]),
        Ok(num(12))
    );
    assert_eq!(
        f.execute(&[num(10), num(3), Value::Bool(false)]),
        Ok(num(6))
    );
    let arithmetic = f
        .ir()
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .filter(|i| matches!(i.operation, core_ir::Operation::Binary { .. }))
        .count();
    assert_eq!(
        arithmetic, 4,
        "the two-operation continuation must not be duplicated into both arms"
    );
    for (index, b) in f.ir().blocks.iter().enumerate() {
        if let core_ir::Terminator::Jump(e) = &b.terminator {
            assert!(e.target.0 > index);
        }
    }
}
#[test]
fn boolean_expressions_and_unused_or_short_circuited_effects() {
    let unit = compile(
        json!(["bool", "bool"]),
        "bool",
        json!(["ret", ["not", ["equal", ["param", 0], ["param", 1]]]]),
    )
    .unwrap();
    assert_eq!(
        unit.functions()[0].execute(&[Value::Bool(true), Value::Bool(false)]),
        Ok(Value::Bool(true))
    );
    let unit = compile(
        json!(["u32", "u32"]),
        "bool",
        json!(["ret", ["different", ["param", 0], ["param", 1]]]),
    )
    .unwrap();
    assert_eq!(
        unit.functions()[0].execute(&[num(0), num(u32::MAX)]),
        Ok(Value::Bool(true))
    );
    let unit = compile(
        json!(["bool"]),
        "bool",
        json!([
            "branch",
            ["param", 0],
            [
                "bind",
                "u32",
                ["add", ["literal", 4294967295u64], ["literal", 1]],
                ["ret", ["boolean", true]]
            ],
            ["ret", ["boolean", false]]
        ]),
    )
    .unwrap();
    assert_eq!(
        unit.functions()[0].execute(&[Value::Bool(false)]),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        unit.functions()[0].execute(&[Value::Bool(true)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
    let unit = compile(json!([]), "u32", json!(["panic"])).unwrap();
    assert_eq!(
        unit.functions()[0].execute(&[]),
        Err(ExecutionError::Trap(Trap::Explicit))
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
}
#[test]
fn bind_types_and_scope_escape_are_rejected() {
    for body in [
        json!(["ret", ["local", 0]]),
        json!([
            "bind",
            "bool",
            ["ret", ["literal", 1]],
            ["ret", ["literal", 0]]
        ]),
        json!([
            "bind",
            "u32",
            [
                "bind",
                "u32",
                ["ret", ["literal", 1]],
                ["ret", ["local", 0]]
            ],
            ["ret", ["local", 1]]
        ]),
        json!(["bind", "u32", ["ret", ["local", 0]], ["ret", ["local", 0]]]),
    ] {
        assert!(compile(json!([]), "u32", body).is_err());
    }
}

#[test]
fn unit_bindings_and_public_input_admission_are_distinct() {
    let unit = compile(
        json!(["u32"]),
        "unit",
        json!([
            "bind",
            "u32",
            ["add", ["param", 0], ["literal", 1]],
            ["bind", "unit", ["ret", ["unit"]], ["ret", ["local", 1]]]
        ]),
    )
    .unwrap();
    assert_eq!(unit.functions()[0].execute(&[num(0)]), Ok(Value::Unit));
    assert_eq!(
        unit.functions()[0].execute(&[num(u32::MAX)]),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    assert!(backend_js::lower_unit(&unit).is_ok());
    let unit = compile(json!(["unit"]), "unit", json!(["ret", ["param", 0]])).unwrap();
    assert_eq!(unit.functions()[0].execute(&[Value::Unit]), Ok(Value::Unit));
    assert!(backend_js::lower_scalar_private(&unit.functions()[0]).is_ok());
    assert!(
        backend_js::lower_unit(&unit).is_err(),
        "legacy public unit arguments must remain rejected"
    );
    for body in [
        json!(["ret", ["unit", 0]]),
        json!(["ret", ["boolean", true]]),
        json!(["bind", "unit", ["ret", ["literal", 1]], ["ret", ["unit"]]]),
    ] {
        assert!(compile(json!([]), "unit", body).is_err());
    }
}
