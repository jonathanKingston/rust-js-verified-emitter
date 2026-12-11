use super::*;
use backend_js::{CheckedExternalTargets, HostImport};
use serde_json::json;
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

fn file(name: &str) -> Vec<u8> {
    fs::read(std::env::var_os(name).unwrap()).unwrap()
}

fn emit(unit: &c::CompilationUnit, targets: &HostTargets) -> String {
    let abi = targets.external.as_ref().unwrap();
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let bindings: Vec<_> = targets
        .imports
        .iter()
        .map(|m| HostImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &bindings,
        &[],
        None,
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .into()
}

#[test]
#[ignore = "requires actual Aeneas drain and layout replay plus the retained TodoMVC source pair"]
fn original_aeneas_public_drain_reuses_the_checked_live_app_guard() {
    let witness = file("AENEAS_DRAIN_PLAN");
    let layout = file("AENEAS_DRAIN_PUBLIC_LAYOUT");
    let provenance = file("AENEAS_DRAIN_LIVE");
    let lean = file("AENEAS_DRAIN_LEAN");
    let lean_object = file("AENEAS_DRAIN_LEAN_OBJECT");
    let llbc = file("AENEAS_DRAIN_LLBC");
    let bindings = file("AENEAS_DRAIN_BINDINGS");
    let source = SourceFiles {
        lean: &lean,
        lean_object: &lean_object,
        llbc: &llbc,
        bindings: &bindings,
    };
    // The focused Lean driver generated and independently replayed these
    // exact fixture bytes, which the compiler's trusted caller supplies.
    let replay = || FunctionalReplay {
        witness: &witness,
        layout: &layout,
    };
    let prepare = |witness, layout, live_provenance| {
        prepare_drain(
            DrainArtifacts {
                witness,
                layout,
                live_provenance,
                source,
            },
            replay(),
        )
    };
    let checked = prepare(&witness, &layout, &provenance).unwrap();
    assert_eq!(checked.declaration(), "TodoMvcModel.unmount");
    assert_eq!(checked.app_nominal(), "TodoMvcModel.App");
    let (unit, targets) = checked.compile("unmount").unwrap();
    let declarations = crate::declarations::emit(&unit).unwrap();
    assert!(declarations.contains(r#""editing": null | { value: number }"#));
    assert!(declarations.ends_with("export function unmount(p0: $Record0): void;\n"));

    let manifest = br#"{"roots":["unmount"],"exports":[{"name":"unmount","function":0}],"boundary":"checked_rust_scalars"}"#;
    let (llbc_unit, llbc_targets) =
        crate::compilation::compile_hosted_llbc_external(&llbc, manifest, &bindings).unwrap();
    let aeneas_js = emit(&unit, &targets);
    assert_eq!(aeneas_js, emit(&llbc_unit, &llbc_targets));
    assert_eq!(declarations, crate::declarations::emit(&llbc_unit).unwrap());

    let mut forged: Value = serde_json::from_slice(&witness).unwrap();
    forged["record"] = json!("Forged.App");
    let forged = serde_json::to_vec(&forged).unwrap();
    // An independent live checker accepts the equivalent guard shape; only
    // replay of the Aeneas declaration can reject this qualified-name forgery.
    let self_hashed =
        serde_json::to_vec(&verify_live_provenance(&forged, source).unwrap()).unwrap();
    assert!(prepare(&forged, &layout, &self_hashed).is_err());
    let mut forged_layout: Value = serde_json::from_slice(&layout).unwrap();
    forged_layout["record"]["nominal"] = json!("Forged.App");
    let forged_layout = serde_json::to_vec(&forged_layout).unwrap();
    assert!(prepare(&witness, &forged_layout, &provenance).is_err());
    let mut forged_live: Value = serde_json::from_slice(&provenance).unwrap();
    forged_live["effects"][1] = json!("observe_after_splice");
    let forged_live = serde_json::to_vec(&forged_live).unwrap();
    assert!(prepare(&witness, &layout, &forged_live).is_err());

    combined_layout_refusals(&checked, &targets);
    let mut process = Command::new("node")
        .args([
            "--input-type=module",
            "--eval",
            include_str!("tests/live.mjs"),
        ])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(aeneas_js.as_bytes())
        .unwrap();
    let result = process.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn combined_layout_refusals(checked: &CheckedDrain, targets: &HostTargets) {
    let mut owned = layout::Owned::new(&checked.guard).unwrap();
    let mut caps = vec![checked.authorized.clone()];
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    let binding = &targets.imports[0];
    let id = c::FunctionId(7);
    let original = owned.record_ids.remove(checked.app_nominal()).unwrap();
    owned.record_ids.insert("Forged.App".into(), original);
    assert!(
        checked
            .lower(&owned.tables(), binding, id, &mut caps, &mut abi)
            .is_err()
    );
    assert!(abi.roots.is_empty());
    owned
        .record_ids
        .insert(checked.app_nominal().into(), original);
    let forged_binding = HostMapping {
        capability: binding.capability,
        specifier: binding.specifier.clone(),
        exported_name: "dom_remove".into(),
    };
    assert!(
        checked
            .lower(&owned.tables(), &forged_binding, id, &mut caps, &mut abi)
            .is_err()
    );
    let combined = checked
        .lower(&owned.tables(), binding, id, &mut caps, &mut abi)
        .unwrap();
    assert_eq!(
        combined.parameters,
        [crate::external_core::drain_root_type(original)]
    );
    assert_eq!(abi.roots, [id]);
}
