use super::*;
use crate::{
    aeneas_drain::{DrainArtifacts, FunctionalReplay, prepare_drain},
    compilation::{
        HostTargets, Program,
        aeneas_live::{self, Registry, SelectedExport},
    },
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    process::{Command, Stdio},
};

fn file(name: &str) -> Vec<u8> {
    fs::read(std::env::var_os(name).unwrap()).unwrap()
}

#[test]
#[ignore = "requires retained actual Aeneas mount, App layout, and checked DOM artifacts"]
fn original_aeneas_mount_listener_tail_uses_the_checked_browser_frame() {
    let witness = file("AENEAS_MOUNT_LISTENERS");
    let lean = file("AENEAS_DRAIN_LEAN");
    let object = file("AENEAS_DRAIN_LEAN_OBJECT");
    let llbc = file("AENEAS_DRAIN_LLBC");
    let bindings = file("AENEAS_DRAIN_BINDINGS");
    let source = SourceFiles {
        lean: &lean,
        lean_object: &object,
        llbc: &llbc,
        bindings: &bindings,
    };
    let tail = prepare_mount_listeners(&witness, &witness, source).unwrap();
    assert_eq!(tail.declaration(), "TodoMvcModel.mount");
    assert_eq!(tail.selectors(), (".new-todo", ".todoapp"));
    assert_eq!(
        tail.tail
            .steps
            .iter()
            .map(|step| (step.event.as_str(), step.action, step.window))
            .collect::<Vec<_>>(),
        [
            ("submit", 0, false),
            ("change", 1, false),
            ("click", 2, false),
            ("dblclick", 3, false),
            ("focusout", 4, false),
            ("keydown", 5, false),
            ("hashchange", 6, true),
        ]
    );
    let mut wrong: serde_json::Value = serde_json::from_slice(&witness).unwrap();
    wrong["steps"][0]["action"] = json!(6);
    assert!(
        prepare_mount_listeners(&serde_json::to_vec(&wrong).unwrap(), &witness, source).is_err()
    );

    let drain = file("AENEAS_DRAIN_PLAN");
    let layout = file("AENEAS_DRAIN_PUBLIC_LAYOUT");
    let provenance = file("AENEAS_DRAIN_LIVE");
    let artifacts = || DrainArtifacts {
        witness: &drain,
        layout: &layout,
        live_provenance: &provenance,
        source,
    };
    let replay = || FunctionalReplay {
        witness: &drain,
        layout: &layout,
    };
    let checked = prepare_drain(artifacts(), replay()).unwrap();
    let (app, drain_targets) = checked.compile("unmount").unwrap();
    let fragments = aeneas_live::prepare(artifacts(), replay(), &witness, &witness).unwrap();
    let mut records = app.records().to_vec();
    let element = c::RecordId(records.len());
    records.push(c::RecordLayout {
        fields: vec![c::RecordField {
            name: "raw".into(),
            ty: WORD,
        }],
    });
    // App, Model, Listener, and Task come from the independently replayed
    // Aeneas layout; only the private scalar handle fixture is added here.
    let ids = BTreeMap::from([
        ("TodoMvcModel.App".into(), c::RecordId(0)),
        ("TodoMvcModel.todo.Model".into(), c::RecordId(1)),
        ("TodoMvcModel.js_dom.Listener".into(), c::RecordId(2)),
        ("TodoMvcModel.todo.Task".into(), c::RecordId(3)),
        ("TodoMvcModel.js_dom.Element".into(), element),
    ]);
    let enums = BTreeMap::from([("TodoMvcModel.todo.Filter".into(), c::EnumId(0))]);
    let layouts = LayoutTables {
        record_ids: &ids,
        enum_ids: &enums,
        records: &records,
        enums: app.enums(),
    };
    let binding = HostMapping {
        capability: c::HostCapabilityId(1),
        specifier: tail.binding.specifier.clone(),
        exported_name: tail.binding.exported_name.clone(),
    };
    let caps = vec![
        c::HostCapability {
            name: "dom_query".into(),
            parameters: vec![WORD, c::Type::Str],
            result: WORD,
        },
        tail.host.clone(),
    ];
    let wrong = HostMapping {
        capability: binding.capability,
        specifier: binding.specifier.clone(),
        exported_name: "dom_remove".into(),
    };
    assert!(tail.lower(&layouts, &wrong, &caps).is_err());
    let mount_export = "mount_listener_fixture";
    let unmount_export = "unmount_listener_fixture";
    let selected = [
        SelectedExport {
            declaration: checked.declaration(),
            public_name: unmount_export,
        },
        SelectedExport {
            declaration: tail.declaration(),
            public_name: mount_export,
        },
    ];
    let registry = || {
        let mut capabilities = caps.clone();
        capabilities.push(app.host_capabilities()[0].clone());
        let original_unlisten = &drain_targets.imports[0];
        let specifier = &binding.specifier;
        Registry {
            program: Program {
                functions: vec![zero_root()],
                records: records.clone(),
                enums: app.enums().to_vec(),
            },
            profile: c::PointerWidth::Bits64,
            declarations: BTreeMap::from([("Fixture.documentRoot".into(), c::FunctionId(0))]),
            record_ids: &ids,
            enum_ids: &enums,
            capabilities,
            targets: HostTargets {
                imports: vec![
                    HostMapping {
                        capability: c::HostCapabilityId(0),
                        specifier: specifier.clone(),
                        exported_name: "dom_query".into(),
                    },
                    HostMapping {
                        capability: binding.capability,
                        specifier: specifier.clone(),
                        exported_name: binding.exported_name.clone(),
                    },
                    HostMapping {
                        capability: c::HostCapabilityId(2),
                        specifier: original_unlisten.specifier.clone(),
                        exported_name: original_unlisten.exported_name.clone(),
                    },
                ],
                ..HostTargets::default()
            },
        }
    };
    let prefix = |tail| Ok(fixture_prefix(element, fragments.selectors().1, tail));
    let mut registry_mismatch = registry();
    registry_mismatch.profile = c::PointerWidth::Bits32;
    assert!(
        fragments
            .assemble(registry_mismatch, &selected, prefix)
            .is_err()
    );
    let mut registry_mismatch = registry();
    registry_mismatch.targets.imports[1].specifier = "./substitute.mjs".into();
    assert!(
        fragments
            .assemble(registry_mismatch, &selected, prefix)
            .is_err()
    );
    let mut aliases = ids.clone();
    aliases.insert("Forged.App".into(), c::RecordId(0));
    let mut registry_mismatch = registry();
    registry_mismatch.record_ids = &aliases;
    assert!(
        fragments
            .assemble(registry_mismatch, &selected, prefix)
            .is_err()
    );
    assert!(
        fragments
            .assemble(
                registry(),
                &[
                    SelectedExport {
                        declaration: "Forged.unmount",
                        public_name: unmount_export
                    },
                    SelectedExport {
                        declaration: selected[1].declaration,
                        public_name: mount_export
                    },
                ],
                prefix
            )
            .is_err()
    );
    assert!(
        fragments
            .assemble(registry(), &selected, |tail| {
                let mut prefix = prefix(tail)?;
                prefix.blocks[0].terminator = c::Terminator::Return(c::ValueId(3));
                Ok(prefix)
            })
            .is_err()
    );

    let (unit, targets) = fragments.assemble(registry(), &selected, prefix).unwrap();
    assert_eq!(
        unit.exports()
            .iter()
            .map(|e| e.function)
            .collect::<Vec<_>>(),
        [c::FunctionId(2), c::FunctionId(1)]
    );
    let abi = targets.external.as_ref().unwrap();
    assert_eq!(abi.roots, [c::FunctionId(2)]);
    assert_eq!(unit.external_abi(), Some(abi));
    let effects: Vec<_> = abi.capabilities.iter().map(|effect| effect.id).collect();
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|target| HostImport {
            capability: target.capability,
            specifier: &target.specifier,
            exported_name: &target.exported_name,
        })
        .collect();
    let emitted = backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    let declarations = crate::declarations::emit(&unit).unwrap();
    assert!(declarations.contains("Array<$Record2>"));
    assert!(declarations.contains("export function mount_listener_fixture(): $Record0;"));
    assert!(declarations.contains("export function unmount_listener_fixture(p0: $Record0): void;"));
    assert_eq!(declarations.matches("export function").count(), 2);
    let mut process = Command::new("node")
        .args([
            "--input-type=module",
            "--eval",
            include_str!("tests/frame.mjs"),
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    process
        .stdin
        .take()
        .unwrap()
        .write_all(emitted.source().as_bytes())
        .unwrap();
    let result = process.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

fn zero_root() -> c::Function {
    c::Function {
        parameters: vec![],
        result: WORD,
        blocks: vec![c::Block {
            parameters: vec![],
            instructions: vec![c::Instruction {
                result: c::ValueId(0),
                operation: c::Operation::Literal(c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 0,
                }),
            }],
            terminator: c::Terminator::Return(c::ValueId(0)),
        }],
    }
}

// This driver only builds the fixture Model and calls the original query host.
// It stands in for the not-yet-linked restore, route, and renderer prefix.
fn fixture_prefix(
    element: c::RecordId,
    selector: &str,
    listener_tail: c::FunctionId,
) -> c::Function {
    use c::{Operation as Op, ValueId as V};
    let instructions = [
        Op::VectorEmpty(c::VectorElement::Record(c::RecordId(3))),
        Op::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 1,
        }),
        Op::EnumConstruct {
            layout: c::EnumId(0),
            discriminant: 0,
        },
        Op::Record {
            record: c::RecordId(1),
            fields: vec![V(0), V(1), V(2)],
        },
        Op::Call {
            function: c::FunctionId(0),
            arguments: vec![],
        },
        Op::Literal(c::Value::Str(selector.into())),
        Op::HostCall {
            capability: c::HostCapabilityId(0),
            arguments: vec![V(4), V(5)],
        },
        Op::Record {
            record: element,
            fields: vec![V(6)],
        },
        Op::Call {
            function: listener_tail,
            arguments: vec![V(3), V(7)],
        },
    ]
    .into_iter()
    .enumerate()
    .map(|(i, operation)| c::Instruction {
        result: V(i),
        operation,
    })
    .collect();
    c::Function {
        parameters: vec![],
        result: c::Type::Record(c::RecordId(0)),
        blocks: vec![c::Block {
            parameters: vec![],
            instructions,
            terminator: c::Terminator::Return(V(8)),
        }],
    }
}
