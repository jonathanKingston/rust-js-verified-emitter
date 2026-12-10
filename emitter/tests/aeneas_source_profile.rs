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

// Synthetic interchange controls: discovery must visit the same effect grammar
// that lowering accepts, including the actual scanner's nested checked read.
#[test]
fn byte_slice_read_effect_is_discovered_in_bind_and_loop() {
    for body in [
        json!([
            "bind",
            "usize",
            ["ret", ["cast", "usize", ["param", 1]]],
            ["byte_slice_get", ["param", 0], ["local", 0]]
        ]),
        json!([
            "loop",
            "u8",
            ["u32"],
            [["literal", 0]],
            [
                "bind",
                "usize",
                ["ret", ["cast", "usize", ["local", 0]]],
                [
                    "bind",
                    "u8",
                    ["byte_slice_get", ["param", 0], ["local", 1]],
                    ["done", ["local", 2]]
                ]
            ]
        ]),
    ] {
        let doc = serde_json::to_vec(&json!({"version":1,"functions":[{
            "name":"read","parameters":["byte_slice","u32"],"result":"u8","body":body
        }]}))
        .unwrap();
        // This compatibility API cannot supply source artifacts. Reaching this
        // precise final guard proves the recognized body was lowered first.
        assert_eq!(
            llbc_emit_js::aeneas_core::lower_unit(&doc, &["read".into()]).unwrap_err(),
            "pointer-aware Aeneas requires validated whole-unit source artifacts"
        );
    }
}
