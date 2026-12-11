use super::*;
use crate::aeneas_drain::{DrainArtifacts, FunctionalReplay, prepare_drain};
use backend_js::HostImport;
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
    let app = prepare_drain(
        DrainArtifacts {
            witness: &drain,
            layout: &layout,
            live_provenance: &provenance,
            source,
        },
        FunctionalReplay {
            witness: &drain,
            layout: &layout,
        },
    )
    .unwrap();
    let (app, _) = app.compile("unmount").unwrap();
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
    let listeners = tail.lower(&layouts, &binding, &caps).unwrap();
    let driver = driver(element, tail.selectors().1);
    let unit = c::CompilationUnit::validate_with_hosts(
        vec![driver, listeners],
        vec![c::Export {
            name: "mount_listener_fixture".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        records,
        app.enums().to_vec(),
        caps,
    )
    .unwrap();
    let imports = [
        HostImport {
            capability: c::HostCapabilityId(0),
            specifier: &binding.specifier,
            exported_name: "dom_query",
        },
        HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        },
    ];
    let emitted = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
    assert!(
        crate::declarations::emit(&unit)
            .unwrap()
            .contains("Array<$Record2>")
    );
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

fn driver(element: c::RecordId, selector: &str) -> c::Function {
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
        Op::Literal(c::Value::UInt {
            ty: c::UInt::U32,
            value: 0,
        }),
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
            function: c::FunctionId(1),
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
