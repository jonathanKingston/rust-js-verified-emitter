use core_ir::{ExecutionError, FunctionId, Trap, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn num(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn declaration(name: &str, params: Json, result: &str, body: Json) -> Json {
    json!({"name":name,"parameters":params,"result":result,"body":body})
}
fn fixture() -> Json {
    json!({"version":1,"functions":[
        declaration("N.root",json!(["u32","u32"]),"u32",json!(["bind","u32",["call","N.subtract",[["param",1],["param",0]]],["bind","unit",["call","N.check",[["local",0]]],["call","N.consume",[["unit"],["local",0]]]]])),
        declaration("N.subtract",json!(["u32","u32"]),"u32",json!(["sub",["param",0],["param",1]])),
        declaration("N.check",json!(["u32"]),"unit",json!(["bind","u32",["add",["param",0],["literal",1]],["ret",["unit"]]])),
        declaration("N.consume",json!(["unit","u32"]),"u32",json!(["ret",["param",1]]))
    ]})
}
fn compile(doc: &Json, roots: &[&str], export: usize) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("aeneas",&serde_json::to_vec(doc).unwrap(),&serde_json::to_vec(&json!({"roots":roots,"exports":[{"name":"run","function":export}],"boundary":"checked_rust_scalars"})).unwrap())
}
#[test]
fn closed_calls_preserve_argument_order_private_unit_and_unused_overflow() {
    let unit = compile(&fixture(), &["N.root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 4);
    for a in [0u32, 1, 7, 0x80000000, u32::MAX] {
        for b in [0u32, 1, 9, 0x80000000, u32::MAX] {
            let expected = match b.checked_sub(a) {
                None => Err(ExecutionError::Trap(Trap::Underflow)),
                Some(n) if n == u32::MAX => Err(ExecutionError::Trap(Trap::Overflow)),
                Some(n) => Ok(num(n)),
            };
            assert_eq!(
                unit.execute(FunctionId(0), &[num(a), num(b)], 1000),
                expected
            );
        }
    }
    assert!(backend_js::lower_unit(&unit).is_ok());
    assert!(compile(&fixture(), &["N.root"], 1).is_err());
    let reordered = compile(&fixture(), &["N.check", "N.root"], 1).unwrap();
    assert_eq!(reordered.functions().len(), 4);
    assert_eq!(
        reordered.execute(FunctionId(1), &[num(1), num(9)], 1000),
        Ok(num(8))
    );
}
#[test]
fn mutual_calls_resolve_by_full_identity_and_restore_frames() {
    let even = declaration(
        "Left.same",
        json!(["u32"]),
        "bool",
        json!([
            "branch",
            ["equal", ["param", 0], ["literal", 0]],
            ["ret", ["boolean", true]],
            [
                "bind",
                "u32",
                ["sub", ["param", 0], ["literal", 1]],
                ["call", "Right.same", [["local", 0]]]
            ]
        ]),
    );
    let odd = declaration(
        "Right.same",
        json!(["u32"]),
        "bool",
        json!([
            "branch",
            ["equal", ["param", 0], ["literal", 0]],
            ["ret", ["boolean", false]],
            [
                "bind",
                "u32",
                ["sub", ["param", 0], ["literal", 1]],
                ["call", "Left.same", [["local", 0]]]
            ]
        ]),
    );
    let unit = compile(
        &json!({"version":1,"functions":[even,odd]}),
        &["Left.same", "Right.same"],
        0,
    )
    .unwrap();
    for n in 0..32 {
        for i in 0..2 {
            assert_eq!(
                unit.execute(FunctionId(i), &[num(n)], 10000),
                Ok(Value::Bool((n % 2 == 0) == (i == 0)))
            );
        }
    }
    assert!(backend_js::lower_unit(&unit).is_ok());
}
#[test]
fn malformed_calls_never_bypass_closed_signature_validation() {
    for mutation in 0..10 {
        let mut doc = fixture();
        match mutation {
            0 => doc["functions"][0]["body"][2][1] = json!("Missing"),
            1 => doc["functions"][0]["body"][2][2] = json!([]),
            2 => doc["functions"][0]["body"][2][2] = json!([["boolean", true], ["param", 0]]),
            3 => doc["functions"][0]["body"][2][2] = json!(0),
            4 => doc["functions"][1]["name"] = json!("N.root"),
            5 => doc["functions"][1]["body"] = json!(["ret", ["boolean", false]]),
            6 => doc["functions"][0]["body"][3][2] = json!(["call", "N.check", [["local", 99]]]),
            7 => {
                doc["functions"][0]["body"][2] = json!([
                    "call",
                    "N.subtract",
                    [["param", 1], ["param", 0]],
                    "trusted_u32"
                ])
            }
            8 => {
                doc["functions"][0]["body"] =
                    json!(["ret", ["call", "N.subtract", [["param", 0], ["param", 1]]]])
            }
            _ => doc["functions"][1]["parameters"] = json!(["unit", "u32"]),
        }
        assert!(
            compile(&doc, &["N.root"], 0).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn contextual_calls_require_units_and_nontermination_has_only_reference_fuel() {
    let mut doc = fixture();
    doc["functions"][0]["body"] = json!(["call", "N.root", [["param", 0], ["param", 1]]]);
    let unit = compile(&doc, &["N.root"], 0).unwrap();
    assert_eq!(unit.functions().len(), 1);
    assert_eq!(
        unit.execute(FunctionId(0), &[num(0), num(1)], 4096),
        Err(ExecutionError::StepLimit)
    );
    assert!(
        llbc_emit_js::aeneas_core::lower(&serde_json::to_vec(&doc).unwrap(), &["N.root".into()])
            .is_err()
    );
    assert!(backend_js::lower_scalar_private(&unit.functions()[0]).is_err());
}

#[test]
fn only_reachable_dependencies_count_toward_the_explicit_budget() {
    let mut entries = Vec::new();
    for i in 0..256 {
        entries.push(declaration(
            &format!("f{i}"),
            json!(["u32"]),
            "u32",
            if i == 255 {
                json!(["ret", ["param", 0]])
            } else {
                json!(["call", format!("f{}", i + 1), [["param", 0]]])
            },
        ));
    }
    let mut doc = json!({"version":1,"functions":entries});
    let unit = compile(&doc, &["f0"], 0).unwrap();
    assert_eq!(unit.functions().len(), 256);
    assert_eq!(unit.execute(FunctionId(0), &[num(7)], 2000), Ok(num(7)));
    doc["functions"].as_array_mut().unwrap().push(declaration(
        "poison",
        json!(["u32"]),
        "u32",
        json!(["unsupported_effect"]),
    ));
    assert!(compile(&doc, &["f0"], 0).is_ok());
    doc["functions"][255]["body"] = json!(["call", "poison", [["param", 0]]]);
    assert!(
        compile(&doc, &["f0"], 0)
            .unwrap_err()
            .contains("function budget")
    );
}
