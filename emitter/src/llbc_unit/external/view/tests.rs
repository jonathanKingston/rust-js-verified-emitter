use super::*;
use backend_js::{CheckedExternalTargets, CheckedOwnedRecordImport};
use std::{
    ffi::OsStr,
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const VIEW: c::FunctionId = c::FunctionId(1);
const NEXT: c::FunctionId = c::FunctionId(2);
const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const EVIDENCE: c::RecordId = c::RecordId(3);
const FILTER: c::EnumId = c::EnumId(0);
const CHECKED: c::HostCapabilityId = c::HostCapabilityId(0);
const EDITING: c::Type = c::Type::External(c::ExternalType::OptionalU32Observation {
    record: APP,
    field: 1,
});

fn schema(fields: &[(&str, c::Type)]) -> c::RecordLayout {
    c::RecordLayout {
        fields: fields
            .iter()
            .map(|&(name, ty)| c::RecordField {
                name: name.into(),
                ty,
            })
            .collect(),
    }
}

fn fixture() -> Layout {
    Layout {
        model: MODEL,
        task: TASK,
        filter: FILTER,
        tasks_field: 0,
        filter_field: 2,
        completion_field: 1,
        clone_fields: [0, 1, 2],
        cases: vec![
            (0, Selection::Constant(true)),
            (1, Selection::NotDone),
            (2, Selection::Done),
        ],
    }
}

fn emitted(profile: c::PointerWidth, layout: &Layout) -> String {
    let mut capabilities = vec![c::HostCapability {
        name: "observe".into(),
        parameters: vec![c::Type::Str, c::Type::Record(EVIDENCE)],
        result: c::Type::Unit,
    }];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let view = lower(
        layout,
        EDITING,
        NEXT,
        &mut Effects {
            function: VIEW,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    )
    .unwrap();
    let mut continuation = Effects {
        function: NEXT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let [active, total, filter, rows, option] = layout.continuation_parameters(EDITING);
    let matches = continuation.add(
        "observe_final_filter",
        c::ExternalEffect::MatchesEnum {
            record: MODEL,
            field: layout.filter_field,
        },
        &[filter, c::Type::Enum(FILTER)],
        c::Type::Bool,
    );
    let is_null = continuation.add(
        "observe_editing",
        c::ExternalEffect::IsNullOptionalU32 {
            record: APP,
            field: 1,
        },
        &[option],
        c::Type::Bool,
    );
    let deliver = continuation.add(
        "observe_view",
        c::ExternalEffect::CallDetachedRecord {
            record: EVIDENCE,
            checked_host: CHECKED,
        },
        &[
            c::Type::Str,
            active,
            total,
            rows,
            c::Type::Bool,
            c::Type::Bool,
        ],
        c::Type::Unit,
    );
    let next = c::Function {
        parameters: vec![active, total, filter, rows, option],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![
                (c::ValueId(0), active),
                (c::ValueId(1), total),
                (c::ValueId(2), filter),
                (c::ValueId(3), rows),
                (c::ValueId(4), option),
            ],
            instructions: vec![
                instruction(
                    5,
                    c::Operation::EnumConstruct {
                        layout: FILTER,
                        discriminant: 2,
                    },
                ),
                host(6, matches, &[2, 5]),
                host(7, is_null, &[4]),
                instruction(8, c::Operation::Literal(c::Value::Str("view".into()))),
                host(9, deliver, &[8, 0, 1, 3, 6, 7]),
            ],
            terminator: c::Terminator::Return(c::ValueId(9)),
        }],
    };
    let app = c::Type::External(c::ExternalType::Record {
        record: APP,
        access: super::super::RW,
    });
    let mut driver = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let capture = driver.add(
        "driver_capture_model",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: super::super::RW,
            access: RO,
        },
        &[app],
        view.parameters[0],
    );
    let capture_editing = driver.add(
        "driver_capture_editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: APP,
            field: 1,
            access: super::super::RW,
        },
        &[app],
        EDITING,
    );
    // Only this fixture driver is a public entry. The View and its consumer
    // get observations through ordinary internal Core calls.
    let root = c::Function {
        parameters: vec![app],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), app)],
            instructions: vec![
                host(1, capture, &[0]),
                host(2, capture_editing, &[0]),
                instruction(
                    3,
                    c::Operation::Call {
                        function: VIEW,
                        arguments: vec![c::ValueId(1), c::ValueId(2)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    };
    let tasks = c::Type::Vector(c::VectorElement::Record(TASK));
    let targets: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![root, view, next],
        vec![c::Export {
            name: "test_view".into(),
            function: ROOT,
        }],
        profile,
        vec![
            schema(&[
                ("model", c::Type::Record(MODEL)),
                (
                    "editing",
                    c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                ),
            ]),
            schema(&[
                ("tasks", tasks),
                ("next_id", U32),
                ("filter", c::Type::Enum(FILTER)),
            ]),
            schema(&[
                ("id", U32),
                ("done", c::Type::Bool),
                ("title", c::Type::String),
            ]),
            schema(&[
                ("active", U32),
                ("total", U32),
                ("rows", tasks),
                ("completedFilter", c::Type::Bool),
                ("editingNull", c::Type::Bool),
            ]),
        ],
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        capabilities,
        abi,
    )
    .unwrap();
    let imports = [CheckedOwnedRecordImport {
        capability: CHECKED,
        specifier: "data:text/javascript,export function observe(key,value){globalThis.observeView(key,value)}",
        exported_name: "observe",
    }];
    assert!(
        backend_js::lower_unit_with_external_targets(
            &unit,
            &[],
            &imports,
            None,
            CheckedExternalTargets {
                roots: &[ROOT],
                effects: &[]
            },
        )
        .is_err()
    );
    backend_js::lower_unit_with_external_targets(
        &unit,
        &[],
        &imports,
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &targets,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

fn run_node(js: &str, legacy: Option<&OsStr>) {
    let mut node = Command::new("node");
    if let Some(legacy) = legacy {
        node.env("LLBC_LIVE_VIEW_TEST_LEGACY", legacy);
    } else {
        node.env_remove("LLBC_LIVE_VIEW_TEST_LEGACY");
    }
    let mut node = node
        .args(["--input-type=module", "-e", include_str!("oracle.mjs")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin.take().unwrap().write_all(js.as_bytes()).unwrap();
    let output = node.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn view_generated_control_flow_preserves_live_order() {
    let layout = fixture();
    for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
        run_node(&emitted(profile, &layout), None);
    }
}

#[test]
#[ignore = "requires frozen unchanged TodoMVC LLBC and its scoped legacy JS oracle"]
fn view_exact_source_lowering_agrees_with_unchanged_legacy() {
    use crate::scalar_core::{fieldless_enums::Enums, vectors::bounded_map::live_view::certify};
    let path = std::env::var_os("LLBC_LIVE_VIEW_ACTUAL").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut inventory = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("view"))
        .filter_map(|candidate| certify(&source, candidate).ok());
    let view = inventory.next().expect("checked unchanged View producer");
    assert!(inventory.next().is_none());
    let roles = view.roles();
    assert_eq!(view.declaration().def_id, 124);
    assert!(Layout::from_source(&view, &RecordContext::default()).is_err());
    let mut enums = Enums::identify(&source);
    let adt = l::Adt {
        id: roles.filter_type,
        generics: ["regions", "types", "const_generics", "trait_refs"]
            .into_iter()
            .map(|key| (key.into(), vec![]))
            .collect(),
        builtin: None,
    };
    assert!(enums.select(&adt).unwrap());
    let records = RecordContext {
        ids: [(roles.model, MODEL), (roles.task, TASK)].into(),
        enums,
        ..RecordContext::default()
    };
    let layout = Layout::from_source(&view, &records).unwrap();
    let js = emitted(roles.pointer_width, &layout);
    assert_eq!(js, emitted(roles.pointer_width, &fixture()));
    let legacy = std::env::var_os("LLBC_LIVE_VIEW_TEST_LEGACY").unwrap();
    run_node(&js, Some(&legacy));
}

#[test]
fn view_refuses_a_non_observed_editing_parameter() {
    let mut capabilities = vec![];
    let mut abi = c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    };
    let mut effects = Effects {
        function: VIEW,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    assert_eq!(
        lower(
            &fixture(),
            c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            NEXT,
            &mut effects
        )
        .unwrap_err(),
        "live View requires the original optional editing observation",
    );
    assert!(capabilities.is_empty() && abi.capabilities.is_empty());
}
