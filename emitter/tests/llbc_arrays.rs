//! Integrated admission controls using a labelled retained-schema derivative.
//! Fresh source/native host/Wasm32 evidence is produced by the Node harness.
use core_ir::{FunctionId, Operation, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn schema() -> Json {
    serde_json::from_str(include_str!("fixtures/llbc-array-schema.json")).unwrap()
}
fn caller(source: &mut Json) -> &mut Json {
    source["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|f| f["item_meta"]["is_local"] == true)
        .unwrap()
}
fn compile(source: &Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("llbc",&serde_json::to_vec(source).unwrap(),br#"{"roots":["indexed_value"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"}"#)
}
fn u(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: value.into(),
    }
}
#[test]
fn checked_intrinsic_is_erased_only_after_plan_and_get_remains_effectful() {
    let unit = compile(&schema()).unwrap();
    assert_eq!(unit.functions().len(), 1);
    let instructions: Vec<_> = unit.functions()[0]
        .ir()
        .blocks
        .iter()
        .flat_map(|b| &b.instructions)
        .collect();
    assert_eq!(
        instructions
            .iter()
            .filter(|i| matches!(i.operation, Operation::ArrayGet { .. }))
            .count(),
        1
    );
    assert!(!instructions.iter().any(|i| matches!(
        i.operation,
        Operation::Call { .. } | Operation::RecordAllocate { .. }
    )));
    for (n, expected) in [(0, 7), (1, 11)] {
        assert_eq!(
            unit.execute(FunctionId(0), &[u(n)], 1000).unwrap(),
            u(expected)
        );
    }
    for n in [2, u32::MAX] {
        assert!(unit.execute(FunctionId(0), &[u(n)], 1000).is_err());
    }
    backend_js::lower_unit(&unit).unwrap();
}
#[test]
fn planning_does_not_initialize_real_array_bindings() {
    let mut source = schema();
    let sequence = caller(&mut source)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let before_read = sequence
        .iter()
        .position(|s| s["kind"].get("Borrowck").is_some())
        .unwrap();
    sequence.insert(before_read, json!({"kind":{"StorageDead":2}}));
    assert!(compile(&source).unwrap_err().contains("uninitialized"));
}
#[test]
fn ordinary_unsupported_dead_rvalue_is_not_plan_owned() {
    let mut source = schema();
    let sequence = caller(&mut source)["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap();
    let mut bad = sequence
        .iter()
        .find(|s| s["kind"].get("Assign").is_some())
        .unwrap()
        .clone();
    let scalar = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    bad["kind"]["Assign"] = json!([{"kind":{"Local":0},"ty":scalar},{"Use":[{"Const":{"Untagged":{"kind":{"Integer":{"Unsigned":["U32","4294967296"]}},"ty":scalar}}},"Yes"]}]);
    sequence.push(bad);
    assert!(compile(&source).is_err());
}
