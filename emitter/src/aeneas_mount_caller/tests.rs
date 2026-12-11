use super::*;
use crate::aeneas_drain;

use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires the pinned actual TodoMVC source, private IR and compiler-owned Lean replays"]
fn compose_actual_mount_caller() {
    let read = |name| fs::read(env::var(name).unwrap()).unwrap();
    let lean = read("AENEAS_MOUNT_LEAN");
    let lean_object = read("AENEAS_MOUNT_OBJECT");
    let llbc = read("AENEAS_MOUNT_LLBC");
    let bindings = read("AENEAS_MOUNT_BINDINGS");
    let source = aeneas_drain::SourceFiles {
        lean: &lean,
        lean_object: &lean_object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let drain = read("AENEAS_MOUNT_DRAIN");
    let layout = read("AENEAS_MOUNT_LAYOUT");
    let live =
        serde_json::to_vec(&crate::aeneas_drain::verify_live_provenance(&drain, source).unwrap())
            .unwrap();
    let caller = read("AENEAS_MOUNT_CALLER");
    let storage = read("AENEAS_MOUNT_STORAGE");
    let listeners = read("AENEAS_MOUNT_LISTENERS");
    // These exact artifacts are outputs of the prerequisite independent Lean replays.
    let prepare_caller = |candidate: &[u8], source| {
        prepare(
            Replay {
                witness: candidate,
                trusted: &caller,
            },
            Replay {
                witness: &storage,
                trusted: &storage,
            },
            Replay {
                witness: &listeners,
                trusted: &listeners,
            },
            DrainArtifacts {
                witness: &drain,
                layout: &layout,
                live_provenance: &live,
                source,
            },
            FunctionalReplay {
                witness: &drain,
                layout: &layout,
            },
        )
    };
    let mut forged = caller.clone();
    forged.push(b' ');
    assert!(prepare_caller(&forged, source).is_err());
    let stale = aeneas_drain::SourceFiles {
        lean: b"stale",
        ..source
    };
    assert!(prepare_caller(&caller, stale).is_err());
    let caller = prepare_caller(&caller, source).unwrap();

    // Runtime diagnostic through the real private extractor output. The ordinary
    // source-profile/public entry point must continue to refuse this envelope.
    let private = read("AENEAS_MOUNT_PRIVATE_IR");
    let raw: Value = serde_json::from_slice(&private).unwrap();
    let mut doc = raw["private_aeneas_result"].clone();
    let roots = [
        &caller.plan.route,
        &caller.plan.install,
        &caller.plan.apply,
        &caller.plan.required,
        &caller.plan.focus,
    ]
    .into_iter()
    .cloned()
    .collect::<Vec<_>>();
    let source: crate::llbc::Source = serde_json::from_slice(&llbc).unwrap();
    assert!(crate::aeneas_core::source_profile(&private, None).is_err());
    // The private mount graph has no unmount; the drain binds this original
    // declaration separately and asks the same host linker to check it.
    let hosts = doc["hosts"].as_array_mut().unwrap();
    assert!(hosts.iter().all(|host| host["symbol"] != "dom_unlisten"));
    hosts.push(json!({
        "name": "TodoMvcModel.js_dom.dom_unlisten",
        "symbol": "dom_unlisten", "parameters": ["u32"], "result": "unit"
    }));
    let document = serde_json::to_vec(&doc).unwrap();
    assert_eq!(
        crate::aeneas_core::lower_hosted_program(&document, &roots, &source, &bindings).err(),
        Some("unsupported Aeneas result/effect node".into())
    );
    let mut wrong_vector = doc.clone();
    let function = wrong_vector["functions"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|func| func["name"] == "TodoMvcModel.todo.snapshot_loop")
        .unwrap();
    fn change_append(node: &mut Value) -> bool {
        let Some(parts) = node.as_array_mut() else {
            return false;
        };
        if parts.first().and_then(Value::as_str) == Some("vector_append") {
            parts[1] = json!({"record": 2});
            return true;
        }
        parts.iter_mut().any(change_append)
    }
    assert!(change_append(&mut function["body"]));
    assert_eq!(
        crate::aeneas_core::lower_private_render_program(
            &serde_json::to_vec(&wrong_vector).unwrap(),
            &roots,
            &source,
            &bindings
        )
        .err(),
        Some("functional vector append element type mismatch".into())
    );
    let product_ids = doc["records"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, record)| {
            let name = record["name"].as_str().unwrap();
            // Exporter-generated private product layouts do not have nominal Rust
            // names and never occupy original App, Model or host record slots.
            let name = if name == format!("_product{i}") {
                format!("TodoMvcModel.PrivateProduct.{name}")
            } else {
                name.to_owned()
            };
            (name, c::RecordId(i))
        })
        .collect::<BTreeMap<_, _>>();
    let enum_ids = doc["enums"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, layout)| (layout["name"].as_str().unwrap().to_owned(), c::EnumId(i)))
        .collect::<BTreeMap<_, _>>();
    let declarations = roots
        .iter()
        .enumerate()
        .map(|(i, name)| (name.clone(), c::FunctionId(i)))
        .collect::<BTreeMap<_, _>>();
    let registry = || {
        let (program, capabilities, targets) =
            crate::aeneas_core::lower_private_render_program(&document, &roots, &source, &bindings)
                .unwrap_or_else(|error| {
                    let results = roots
                        .iter()
                        .map(|root| {
                            (
                                root.as_str(),
                                crate::aeneas_core::lower_private_render_program(
                                    &document,
                                    std::slice::from_ref(root),
                                    &source,
                                    &bindings,
                                )
                                .err(),
                            )
                        })
                        .collect::<Vec<_>>();
                    panic!("actual mount helper graph: {error} {results:?}")
                });
        Registry {
            program,
            capabilities,
            targets,
            declarations: declarations.clone(),
            profile: c::PointerWidth::Bits64,
            record_ids: &product_ids,
            enum_ids: &enum_ids,
        }
    };
    let selects = [
        SelectedExport {
            declaration: &caller.plan.mount,
            public_name: "mount",
        },
        SelectedExport {
            declaration: "TodoMvcModel.unmount",
            public_name: "unmount",
        },
    ];
    let mut mismatch = registry();
    mismatch
        .declarations
        .insert(caller.plan.route.clone(), c::FunctionId(1));
    assert!(caller.assemble(mismatch, &selects).is_err());
    let emit = || {
        let (unit, targets) = caller.assemble(registry(), &selects).unwrap();
        let abi = targets.external.unwrap();
        let effects = abi
            .capabilities
            .iter()
            .map(|effect| effect.id)
            .collect::<Vec<_>>();
        let imports = targets
            .imports
            .iter()
            .map(|item| HostImport {
                capability: item.capability,
                specifier: &item.specifier,
                exported_name: &item.exported_name,
            })
            .collect::<Vec<_>>();
        let owned = targets
            .owned_imports
            .iter()
            .map(|item| CheckedOwnedRecordImport {
                capability: item.capability,
                specifier: &item.specifier,
                exported_name: &item.exported_name,
            })
            .collect::<Vec<_>>();
        let wire_imports = targets
            .wire_imports
            .iter()
            .map(|item| CheckedWireImport {
                capability: item.capability,
                specifier: &item.specifier,
                exported_name: &item.exported_name,
            })
            .collect::<Vec<_>>();
        let fields = targets
            .wire_fields
            .iter()
            .map(|item| WireFieldTarget {
                capability: item.capability,
                field: item.field,
            })
            .collect::<Vec<_>>();
        let generated = backend_js::lower_unit_with_external_targets(
            &unit,
            &imports,
            &owned,
            Some(CheckedWireTargets {
                imports: &wire_imports,
                fields: &fields,
            }),
            CheckedExternalTargets {
                roots: &abi.roots,
                effects: &effects,
            },
        )
        .unwrap();
        assert_eq!(
            unit.exports()
                .iter()
                .map(|entry| entry.name.as_str())
                .collect::<Vec<_>>(),
            ["mount", "unmount"]
        );
        let declarations = crate::declarations::emit(&unit).unwrap();
        (generated.source().to_owned(), declarations)
    };
    let (javascript, declarations) = emit();
    let repeated = emit();
    assert_eq!(javascript, repeated.0);
    assert_eq!(declarations, repeated.1);
    let out = PathBuf::from(env::var("AENEAS_MOUNT_OUT").unwrap());
    fs::write(out.join("repeat.mjs"), repeated.0).unwrap();
    fs::write(out.join("repeat.d.mts"), repeated.1).unwrap();
    fs::write(out.join("todo-dom.mjs"), javascript).unwrap();
    fs::write(out.join("todo-dom.d.mts"), declarations).unwrap();
}
