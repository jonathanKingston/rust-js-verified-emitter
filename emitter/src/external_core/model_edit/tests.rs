use super::*;
use crate::scalar_core::{RecordContext, owned_text, vectors};
use backend_js::{CheckedExternalTargets, HostImport};
use owned_text::projected_mut::edits::model_title::{self, Authority};
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

const ROOT: c::FunctionId = c::FunctionId(0);
const EDIT: c::FunctionId = c::FunctionId(1);
const REMOVE: c::FunctionId = c::FunctionId(2);
const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const REPORT: c::HostCapabilityId = c::HostCapabilityId(0);
const INPUT: c::HostCapabilityId = c::HostCapabilityId(1);
const DELEGATE: c::HostCapabilityId = c::HostCapabilityId(2);
const UNIT: c::Type = c::Type::Unit;
const STRING: c::Type = c::Type::String;
const EDITING_FIELD: usize = 1;
const MODEL_FIELD: usize = 0;

fn layout(fields: &[(&str, c::Type)]) -> c::RecordLayout {
    c::RecordLayout {
        fields: fields
            .iter()
            .map(|(name, ty)| c::RecordField {
                name: (*name).into(),
                ty: *ty,
            })
            .collect(),
    }
}

fn checked(source: &l::Source) -> Witness {
    let original = |id| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == id)
            .unwrap()
    };
    let records = RecordContext {
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        vectors: vectors::Intrinsics::identify(source).unwrap(),
        shared_profile: Some(source.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    };
    model_title::check(
        source,
        &records,
        Authority {
            editor: original(120),
            remove: original(117),
            model: 22,
            task: 19,
            vector_field: 0,
            id_field: 0,
            title_field: 2,
        },
    )
    .unwrap()
}

fn build(witness: &Witness, profile: c::PointerWidth) -> c::CompilationUnit {
    let records = vec![
        layout(&[
            ("model", c::Type::Record(MODEL)),
            (
                "editing",
                c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
            ),
        ]),
        layout(&[
            ("tasks", c::Type::Vector(c::VectorElement::Record(TASK))),
            ("next_id", U32),
            ("filter", c::Type::Enum(c::EnumId(0))),
        ]),
        layout(&[("id", U32), ("done", BOOL), ("title", STRING)]),
    ];
    let nominals = BTreeMap::from([(witness.model, MODEL), (witness.task, TASK)]);
    let mut capabilities = vec![
        c::HostCapability {
            name: "report".into(),
            parameters: vec![BOOL],
            result: UNIT,
        },
        c::HostCapability {
            name: "input".into(),
            parameters: vec![U32],
            result: STRING,
        },
        c::HostCapability {
            name: "delegate".into(),
            parameters: vec![],
            result: UNIT,
        },
    ];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let mut edit_effects = Effects {
        function: EDIT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    assert!(
        lower(
            witness,
            &nominals,
            (APP, EDITING_FIELD),
            (witness.editor, REMOVE),
            &mut edit_effects
        )
        .is_err()
    );
    assert!(
        lower(
            witness,
            &nominals,
            (APP, EDITING_FIELD),
            (witness.remove, EDIT),
            &mut edit_effects
        )
        .is_err()
    );
    assert!(
        lower(
            witness,
            &BTreeMap::new(),
            (APP, EDITING_FIELD),
            (witness.remove, REMOVE),
            &mut edit_effects
        )
        .is_err()
    );
    assert!(edit_effects.abi.capabilities.is_empty());
    let target = lower(
        witness,
        &nominals,
        (APP, EDITING_FIELD),
        (witness.remove, REMOVE),
        &mut edit_effects,
    )
    .unwrap();
    assert_eq!(
        target.parameters,
        [record(MODEL), observation(APP, EDITING_FIELD), STR]
    );
    assert_eq!(edit_effects.abi.capabilities.len(), 7);
    let driver = driver(&mut Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    });
    let validate = |functions, capabilities, abi| {
        c::CompilationUnit::validate_with_external_hosts(
            functions,
            vec![c::Export {
                name: "edit".into(),
                function: ROOT,
            }],
            profile,
            records.clone(),
            vec![c::EnumLayout {
                discriminants: vec![0, 1, 2],
            }],
            capabilities,
            abi,
        )
    };
    let typed_remove = c::Function {
        parameters: vec![record(MODEL), U32],
        result: BOOL,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), record(MODEL)), (c::ValueId(1), U32)],
            instructions: vec![instruction(2, c::Operation::Literal(c::Value::Bool(false)))],
            terminator: c::Terminator::Return(c::ValueId(2)),
        }],
    };
    assert!(matches!(
        validate(vec![driver.clone(), target.clone(), typed_remove], capabilities.clone(), abi.clone()),
        Err(c::UnitError::Function {
            function: EDIT,
            error: c::ValidationError::TypeMismatch { expected: U32, actual, .. },
        }) if actual == observation(APP, EDITING_FIELD)
    ));
    let remove = delegate(&mut Effects {
        function: REMOVE,
        capabilities: &mut capabilities,
        abi: &mut abi,
    });
    validate(vec![driver, target, remove], capabilities, abi).unwrap()
}

fn driver(effects: &mut Effects<'_>) -> c::Function {
    let app = record(APP);
    let model = record(MODEL);
    let raw_optional = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: APP,
        field: EDITING_FIELD,
    });
    let capture = effects.add(
        "model",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: MODEL_FIELD,
            parent_access: RW,
            access: RW,
        },
        &[app],
        model,
    );
    let read = effects.add(
        "editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: APP,
            field: EDITING_FIELD,
            access: RW,
        },
        &[app],
        raw_optional,
    );
    let id = effects.add(
        "payload",
        c::ExternalEffect::ReadOptionalU32Payload {
            record: APP,
            field: EDITING_FIELD,
        },
        &[raw_optional],
        observation(APP, EDITING_FIELD),
    );
    let empty = effects.add(
        "empty_editing",
        c::ExternalEffect::IsNullOptionalU32 {
            record: APP,
            field: EDITING_FIELD,
        },
        &[raw_optional],
        BOOL,
    );
    let v = c::ValueId;
    c::Function {
        parameters: vec![app, U32],
        result: UNIT,
        blocks: vec![
            c::Block {
                parameters: vec![(v(0), app), (v(1), U32)],
                instructions: vec![
                    host(2, INPUT, &[1]),
                    host(3, capture, &[0]),
                    host(4, read, &[0]),
                    host(5, empty, &[4]),
                ],
                terminator: c::Terminator::Branch {
                    condition: v(5),
                    yes: edge(2, &[]),
                    no: edge(1, &[2, 3, 4]),
                },
            },
            c::Block {
                parameters: vec![(v(6), STRING), (v(7), model), (v(8), raw_optional)],
                instructions: vec![
                    host(9, id, &[8]),
                    instruction(10, c::Operation::StringAsStr(v(6))),
                    call(11, EDIT, &[7, 9, 10]),
                    host(12, REPORT, &[11]),
                ],
                terminator: c::Terminator::Return(v(12)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![instruction(13, c::Operation::Literal(c::Value::Unit))],
                terminator: c::Terminator::Return(v(13)),
            },
        ],
    }
}

// A focused stand-in for the separately implemented Remove target. Checking
// an opaque identity here makes coercion or a changed call argument observable.
fn delegate(effects: &mut Effects<'_>) -> c::Function {
    let model = record(MODEL);
    let raw = observation(APP, EDITING_FIELD);
    let match_id = effects.add(
        "delegate_id",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[raw, U32],
        BOOL,
    );
    let v = c::ValueId;
    c::Function {
        parameters: vec![model, raw],
        result: BOOL,
        blocks: vec![c::Block {
            parameters: vec![(v(0), model), (v(1), raw)],
            instructions: vec![
                host(2, DELEGATE, &[]),
                word(3, 9),
                host(4, match_id, &[1, 3]),
            ],
            terminator: c::Terminator::Return(v(4)),
        }],
    }
}

fn generated(unit: &c::CompilationUnit) -> String {
    let locations = ["report", "input", "delegate"].map(|name| {
        format!(
            "data:text/javascript,export const {name}=(...args)=>globalThis.editHost('{name}',args)"
        )
    });
    let imports = ["report", "input", "delegate"]
        .iter()
        .zip(&locations)
        .enumerate()
        .map(|(id, (name, specifier))| HostImport {
            capability: c::HostCapabilityId(id),
            specifier,
            exported_name: name,
        })
        .collect::<Vec<_>>();
    let effects = unit
        .external_abi()
        .unwrap()
        .capabilities
        .iter()
        .map(|cap| cap.id)
        .collect::<Vec<_>>();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &[ROOT],
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

#[test]
#[ignore = "requires the retained unchanged TodoMVC LLBC and its legacy JavaScript output"]
fn unchanged_model_edit_matches_legacy_live_effects() {
    let source: l::Source = serde_json::from_slice(
        &fs::read(std::env::var_os("LLBC_MODEL_EDIT_ACTUAL").unwrap()).unwrap(),
    )
    .unwrap();
    let legacy = std::env::var_os("LLBC_MODEL_EDIT_LEGACY").unwrap();
    let symbol = std::env::var("LLBC_MODEL_EDIT_LEGACY_SYMBOL").unwrap_or_else(|_| "$f120".into());
    let unit = build(
        &checked(&source),
        source.translated.pointer_width().unwrap(),
    );
    let emitted = generated(&unit);
    assert_eq!(emitted, generated(&unit));
    let mut node = Command::new("node")
        .args(["--input-type=module", "-e", include_str!("trace.mjs")])
        .env("LLBC_MODEL_EDIT_LEGACY", legacy)
        .env("LLBC_MODEL_EDIT_LEGACY_SYMBOL", symbol)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin
        .take()
        .unwrap()
        .write_all(emitted.as_bytes())
        .unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
