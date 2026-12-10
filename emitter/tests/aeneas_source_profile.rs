//! Synthetic manifest-policy controls; not extracted Rust or proof evidence.
use llbc_emit_js::compilation;
use serde_json::json;

fn fixed() -> Vec<u8> {
    serde_json::to_vec(&json!({"version":1,"functions":[{"name":"fixed","parameters":["u32"],"result":"u32","body":["ret",["param",0]]}]})).unwrap()
}
fn manifest() -> serde_json::Value {
    json!({"roots":["fixed"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"})
}
#[test]
fn absent_profile_keeps_fixed_scalar_compile_and_null_artifacts_are_not_absence() {
    let normal = manifest();
    assert!(
        compilation::compile("aeneas", &fixed(), &serde_json::to_vec(&normal).unwrap()).is_ok()
    );
    let mut null = normal;
    null["source_artifacts"] = serde_json::Value::Null;
    assert!(
        compilation::compile("aeneas", &fixed(), &serde_json::to_vec(&null).unwrap())
            .unwrap_err()
            .contains("unit manifest")
    );
}
#[test]
fn llbc_rejects_foreign_source_artifacts_before_source_decoding() {
    let mut m = manifest();
    m["source_artifacts"] =
        json!({"module_name":"Source","llbc":"{}","lean_module":"import Aeneas\n"});
    assert_eq!(
        compilation::compile("llbc", b"{}", &serde_json::to_vec(&m).unwrap()).unwrap_err(),
        "LLBC does not accept Aeneas source_artifacts"
    );
    assert!(
        compilation::compile("aeneas", &fixed(), &serde_json::to_vec(&m).unwrap())
            .unwrap_err()
            .contains("unused")
    );
}
#[test]
fn incomplete_and_unknown_artifact_fields_refuse() {
    for artifacts in [
        json!({"module_name":"Source"}),
        json!({"module_name":"Source","llbc":"{}","lean_module":"x","unknown":1}),
    ] {
        let mut m = manifest();
        m["source_artifacts"] = artifacts;
        assert!(
            compilation::compile("aeneas", &fixed(), &serde_json::to_vec(&m).unwrap())
                .unwrap_err()
                .contains("unit manifest")
        );
    }
}
