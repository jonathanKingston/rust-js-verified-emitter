use super::*;
use crate::{aeneas_change_set_all, aeneas_event_prefix, aeneas_set_all, compilation};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use serde_json::{Value, json};
use std::{env, fs, path::PathBuf};

fn emit(unit: &c::CompilationUnit, targets: &HostTargets) -> String {
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|binding| HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let owned: Vec<_> = targets
        .owned_imports
        .iter()
        .map(|binding| CheckedOwnedRecordImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let wire: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|binding| CheckedWireImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|binding| WireFieldTarget {
            capability: binding.capability,
            field: binding.field,
        })
        .collect();
    let abi = targets.external.as_ref().unwrap();
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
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
#[ignore = "requires exact unchanged TodoMVC and independent dispatch, Change, Set All and Apply proofs"]
fn binds_change_to_the_existing_readonly_apply_without_changing_browser_bytes() {
    let input = |name| fs::read(env::var_os(name).unwrap()).unwrap();
    let linked = PathBuf::from(env::var_os("AENEAS_CHANGE_LINKED").unwrap());
    let lean = fs::read(linked.join("TodoDomLinked.lean")).unwrap();
    let object = fs::read(linked.join("TodoDomLinked.olean")).unwrap();
    let llbc = input("AENEAS_CHANGE_LLBC");
    let bindings = input("AENEAS_CHANGE_BINDINGS");
    let files = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let dispatch_bytes = input("AENEAS_CHANGE_DISPATCH_WITNESS");
    let dispatch = aeneas_event_prefix::prepare_dispatch(
        aeneas_event_prefix::DispatchArtifacts {
            witness: &dispatch_bytes,
            lean: &lean,
            lean_object: &object,
            llbc: &llbc,
        },
        aeneas_event_prefix::FunctionalReplay {
            witness: &dispatch_bytes,
        },
    )
    .unwrap();
    let set_all_bytes = input("AENEAS_CHANGE_SET_ALL_WITNESS");
    let mutation = aeneas_set_all::prepare_set_all(
        aeneas_set_all::SetAllArtifacts {
            witness: &set_all_bytes,
            source: aeneas_set_all::SourceFiles {
                lean: &lean,
                lean_object: &object,
                llbc: &llbc,
            },
        },
        aeneas_set_all::FunctionalReplay {
            witness: &set_all_bytes,
        },
    )
    .unwrap();
    let change_bytes = input("AENEAS_CHANGE_SITE_WITNESS");
    let change = aeneas_change_set_all::prepare(
        Replay {
            witness: &change_bytes,
            trusted: &change_bytes,
        },
        &dispatch,
        &mutation,
        files,
    )
    .unwrap();
    let witness = input("AENEAS_CHANGE_APPLY_WITNESS");
    let replay = |candidate| Replay {
        witness: candidate,
        trusted: &witness,
    };
    let checked = bind(replay(&witness), &change, files).unwrap();
    let abi = checked.targets().external.as_ref().unwrap();
    crate::llbc_unit::aeneas_change_apply::refuse_confused_apply(
        checked.unit(),
        checked.apply(),
        abi,
    );
    let original: Value = serde_json::from_slice(&witness).unwrap();
    for (field, value) in [
        ("apply", json!("TodoMvcModel.view.render")),
        ("modelField", json!(1)),
        ("editingField", json!(0)),
        ("snapshot", json!("TodoMvcModel.todo.view")),
        ("write", json!("TodoMvcModel.dom_read_json")),
        ("render", json!("TodoMvcModel.apply")),
        ("key", json!("todos-rust-aeneas")),
    ] {
        let mut candidate = original.clone();
        candidate["role"][field] = value;
        let candidate = serde_json::to_vec(&candidate).unwrap();
        // Also exercise the independent source check after exact byte replay.
        let forged = Replay {
            witness: &candidate,
            trusted: &candidate,
        };
        assert!(bind(forged, &change, files).is_err(), "{field}");
    }

    let manifest = br#"{"roots":["mount","on_event","unmount"],"exports":[{"name":"mount","function":0},{"name":"on_event","function":1},{"name":"unmount","function":2}],"boundary":"checked_rust_scalars"}"#;
    let (baseline, baseline_targets) =
        compilation::compile_hosted_llbc_external(&llbc, manifest, &bindings).unwrap();
    let js = emit(checked.unit(), checked.targets());
    assert_eq!(js.as_bytes(), emit(&baseline, &baseline_targets).as_bytes());
    let declarations = crate::declarations::emit(checked.unit()).unwrap();
    assert_eq!(
        declarations.as_bytes(),
        crate::declarations::emit(&baseline).unwrap().as_bytes()
    );
    let output = PathBuf::from(env::var_os("AENEAS_CHANGE_APPLY_OUTPUT").unwrap());
    fs::write(output.join("todo-dom.mjs"), js).unwrap();
    fs::write(output.join("todo-dom.d.mts"), declarations).unwrap();
    println!(
        "Original Change reaches private live Apply Core function {}",
        checked.apply().0
    );
}
