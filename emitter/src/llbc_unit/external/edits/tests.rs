use super::*;
use crate::{llbc_host_capabilities, llbc_unit::external::word, scalar_core::owned_text};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    fs,
    io::Write,
    process::{Command, Stdio},
};

const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const EVENT: c::RecordId = c::RecordId(3);
const ELEMENT: c::RecordId = c::RecordId(4);
const EVENT_TY: c::Type = c::Type::Record(EVENT);
const ELEMENT_TY: c::Type = c::Type::Record(ELEMENT);
const ROOTS: [c::FunctionId; 3] = [c::FunctionId(0), c::FunctionId(1), c::FunctionId(2)];
const BEGIN: c::FunctionId = c::FunctionId(3);
const FINISH: c::FunctionId = c::FunctionId(4);
const KEYBOARD: c::FunctionId = c::FunctionId(5);
const MATCHES: c::FunctionId = c::FunctionId(6);
const CLOSEST: c::FunctionId = c::FunctionId(7);
const TARGET: c::FunctionId = c::FunctionId(8);
const EDIT: c::FunctionId = c::FunctionId(9);
const APPLY: c::FunctionId = c::FunctionId(10);

const LOOK: c::HostCapabilityId = c::HostCapabilityId(0);
const ID: c::HostCapabilityId = c::HostCapabilityId(1);
const VALUE: c::HostCapabilityId = c::HostCapabilityId(2);
const KEY: c::HostCapabilityId = c::HostCapabilityId(3);
const COMPARE: c::HostCapabilityId = c::HostCapabilityId(4);
const PREVENT: c::HostCapabilityId = c::HostCapabilityId(5);
const SAVE: c::HostCapabilityId = c::HostCapabilityId(6);
const RENDER: c::HostCapabilityId = c::HostCapabilityId(7);

fn context<'a>(input: &'a l::Source, bindings: &[u8]) -> RecordContext<'a> {
    let option = l::option_schema::identify(input).unwrap();
    RecordContext {
        option_declaration: input
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        owned_text: owned_text::Intrinsics::identify(input).unwrap(),
        host_regions: llbc_host_capabilities::resolve(input, bindings)
            .unwrap()
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        promoted_globals: input
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        shared_profile: Some(input.translated.pointer_width().unwrap()),
        ..RecordContext::default()
    }
}

fn witnesses(
    input: &l::Source,
    ctx: &RecordContext<'_>,
) -> (CheckedBegin, CheckedFinish, CheckedKeyboard) {
    let decl = |id: usize| input.translated.fun_decls[id].as_ref().unwrap();
    let begin = CheckedBegin::verify(
        input,
        ctx,
        begin::Authority {
            handler: decl(106),
            matches: decl(102),
            target_id: decl(101),
            apply: decl(100),
            app: 17,
            event: 7,
            editing_field: 1,
            selector: ".todo-list label",
        },
    )
    .unwrap();
    let finish = CheckedFinish::verify(
        input,
        ctx,
        finish::Authority {
            handler: decl(107),
            target_id: decl(101),
            closest: decl(73),
            read_value: decl(68),
            edit: decl(120),
            apply: decl(100),
            app: 17,
            event: 7,
            element: 6,
            editing_field: 1,
            model_field: 0,
            selector: ".edit",
        },
    )
    .unwrap();
    let keyboard = CheckedKeyboard::verify(
        input,
        ctx,
        keyboard::Authority {
            narrow: None,
            handler: decl(108),
            matches: decl(102),
            key: decl(74),
            compare: decl(24),
            prevent: decl(75),
            finish: decl(107),
            app: 17,
            event: 7,
            editing_field: 1,
            selector: ".edit",
            keys: ["Enter", "Escape"],
        },
    )
    .unwrap();
    (begin, finish, keyboard)
}

fn typed(parameters: &[c::Type], result: c::Type, blocks: Vec<c::Block>) -> c::Function {
    c::Function {
        parameters: parameters.to_vec(),
        result,
        blocks,
    }
}

fn driver(arm: c::FunctionId, save: bool) -> c::Function {
    let mut input = vec![external(APP, RW), U32];
    let mut body = vec![instruction(
        3,
        c::Operation::Record {
            record: EVENT,
            fields: vec![V(1)],
        },
    )];
    let arguments: &[usize] = if save {
        input.push(U32);
        body.extend([word(4, 0), nonzero(5, 2, 4)]);
        &[0, 3, 5]
    } else {
        &[0, 3]
    };
    body.push(call(6, arm, arguments));
    function(&input, vec![block(0, &input, body, ret(6))])
}

fn nonzero(id: usize, value: usize, zero: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Compare {
            ty: U32,
            op: c::Comparison::NotEqual,
            left: V(value),
            right: V(zero),
        },
    )
}

// Fixtures for already checked private helpers. These preserve their original
// typed signatures; the full caller graph enrolls the independently verified bodies.
fn matches() -> c::Function {
    let input = [EVENT_TY, STR];
    typed(
        &input,
        BOOL,
        vec![block(
            0,
            &input,
            vec![
                handle(2, 0),
                host(3, LOOK, &[2, 1]),
                word(4, 0),
                nonzero(5, 3, 4),
            ],
            ret(5),
        )],
    )
}

fn closest() -> c::Function {
    let input = [EVENT_TY, STR];
    typed(
        &input,
        c::Type::OptionalRecord(ELEMENT),
        vec![
            block(
                0,
                &input,
                vec![
                    handle(2, 0),
                    host(3, LOOK, &[2, 1]),
                    word(4, 0),
                    nonzero(5, 3, 4),
                ],
                branch(5, edge(1, &[3]), edge(2, &[])),
            ),
            block(
                6,
                &[U32],
                vec![
                    instruction(
                        7,
                        c::Operation::Record {
                            record: ELEMENT,
                            fields: vec![V(6)],
                        },
                    ),
                    instruction(8, c::Operation::OptionalRecordSome(V(7))),
                ],
                ret(8),
            ),
            block(
                0,
                &[],
                vec![instruction(9, c::Operation::OptionalRecordNone(ELEMENT))],
                ret(9),
            ),
        ],
    )
}

fn target() -> c::Function {
    typed(
        &[EVENT_TY],
        OPTION,
        vec![
            block(
                0,
                &[EVENT_TY],
                vec![text(1, "li[data-id]"), call(2, CLOSEST, &[0, 1])],
                c::Terminator::MatchOptionalRecord {
                    option: V(2),
                    some: edge(1, &[]),
                    none: edge(3, &[]),
                },
            ),
            block(
                3,
                &[ELEMENT_TY],
                vec![
                    handle(4, 3),
                    host(5, ID, &[4]),
                    word(6, 0),
                    nonzero(7, 5, 6),
                ],
                branch(7, edge(2, &[5]), edge(3, &[])),
            ),
            block(
                8,
                &[U32],
                vec![instruction(9, c::Operation::OptionSome(V(8)))],
                ret(9),
            ),
            block(
                0,
                &[],
                vec![instruction(
                    10,
                    c::Operation::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                )],
                ret(10),
            ),
        ],
    )
}

// A bounded one-row test consumer performs the strict comparison using the
// opaque editing payload. The actual Model edit body has its own source track.
fn edit_one(effects: &mut Effects<'_>) -> c::Function {
    let model = external(MODEL, RW);
    let task = external(TASK, RW);
    let vector = c::Type::External(c::ExternalType::Vector {
        element: TASK,
        access: RW,
    });
    let observed =
        |record, field| c::Type::External(c::ExternalType::U32Observation { record, field });
    let edit_id = observed(APP, 1);
    let task_id = observed(TASK, 0);
    let input = [model, edit_id, STR];
    let capture = effects.add(
        "edit_fixture_vec",
        c::ExternalEffect::CaptureVector {
            record: MODEL,
            field: 0,
            access: RW,
        },
        &[model],
        vector,
    );
    let readonly_vector = c::Type::External(c::ExternalType::Vector {
        element: TASK,
        access: RO,
    });
    let capture_readonly = effects.add(
        "edit_fixture_guard_vec",
        c::ExternalEffect::CaptureVector {
            record: MODEL,
            field: 0,
            access: RO,
        },
        &[model],
        readonly_vector,
    );
    let bound = effects.add(
        "edit_fixture_len",
        c::ExternalEffect::IndexU32BelowLength { element: TASK },
        &[readonly_vector, U32],
        BOOL,
    );
    let index = effects.add(
        "edit_fixture_task",
        c::ExternalEffect::IndexU32Record {
            element: TASK,
            access: RW,
        },
        &[vector, U32],
        task,
    );
    let read_id = effects.add(
        "edit_fixture_id",
        c::ExternalEffect::ReadU32Field {
            record: TASK,
            field: 0,
            access: RW,
        },
        &[task],
        task_id,
    );
    let same = effects.add(
        "edit_fixture_eq",
        c::ExternalEffect::CompareObservedU32 {
            op: c::Comparison::Equal,
        },
        &[task_id, edit_id],
        BOOL,
    );
    let write = effects.add(
        "edit_fixture_title",
        c::ExternalEffect::WriteDataField {
            record: TASK,
            field: 2,
        },
        &[task, OWNED],
        UNIT,
    );
    typed(
        &input,
        BOOL,
        vec![
            block(
                0,
                &input,
                vec![
                    host(3, capture_readonly, &[0]),
                    word(4, 0),
                    host(5, bound, &[3, 4]),
                ],
                branch(5, edge(1, &[0, 1, 2, 4]), edge(3, &[])),
            ),
            block(
                6,
                &[model, edit_id, STR, U32],
                vec![
                    host(10, capture, &[6]),
                    host(11, index, &[10, 9]),
                    host(12, read_id, &[11]),
                    host(13, same, &[12, 7]),
                ],
                branch(13, edge(2, &[11, 8]), edge(3, &[])),
            ),
            block(
                14,
                &[task, STR],
                vec![
                    instruction(16, c::Operation::StringFromStr(V(15))),
                    host(17, write, &[14, 16]),
                    boolean(18, true),
                ],
                ret(18),
            ),
            block(0, &[], vec![boolean(19, false)], ret(19)),
        ],
    )
}

fn apply_fixture(effects: &mut Effects<'_>) -> c::Function {
    let app = external(APP, RO);
    let editing = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: APP,
        field: 1,
    });
    let capture = effects.add(
        "apply_fixture_model",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: RO,
            access: RO,
        },
        &[app],
        external(MODEL, RO),
    );
    let editing = effects.add(
        "apply_fixture_editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: APP,
            field: 1,
            access: RO,
        },
        &[app],
        editing,
    );
    function(
        &[app, BOOL],
        vec![
            block(
                0,
                &[app, BOOL],
                vec![],
                branch(1, edge(1, &[0]), edge(2, &[0])),
            ),
            block(
                2,
                &[app],
                vec![host(3, capture, &[2]), host(4, SAVE, &[])],
                c::Terminator::Jump(edge(2, &[2])),
            ),
            block(
                5,
                &[app],
                vec![
                    host(6, capture, &[5]),
                    host(7, editing, &[5]),
                    host(8, RENDER, &[]),
                ],
                ret(8),
            ),
        ],
    )
}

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

fn unit(
    input: &l::Source,
    records: &RecordContext<'_>,
    profile: c::PointerWidth,
) -> c::CompilationUnit {
    let (begin, finish, keyboard) = witnesses(input, records);
    let mut caps: Vec<_> = [
        ("dom_closest", vec![U32, STR], U32),
        ("dom_get_id", vec![U32], U32),
        ("dom_value", vec![U32], OWNED),
        ("dom_key", vec![U32], OWNED),
        ("dom_text_eq", vec![STR, STR], BOOL),
        ("dom_prevent_default", vec![U32], UNIT),
        ("test_save", vec![], UNIT),
        ("test_render", vec![], UNIT),
    ]
    .into_iter()
    .map(|(name, parameters, result)| c::HostCapability {
        name: name.into(),
        parameters,
        result,
    })
    .collect();
    let mut abi = c::ExternalAbi {
        roots: ROOTS.to_vec(),
        capabilities: vec![],
    };
    let layouts = BTreeMap::from([(17, APP), (22, MODEL), (7, EVENT), (6, ELEMENT)]);
    let ordinary = BTreeMap::from([(44, VALUE), (47, KEY), (48, PREVENT), (50, COMPARE)]);
    let callees = BTreeMap::from([
        (102, MATCHES),
        (73, CLOSEST),
        (101, TARGET),
        (120, EDIT),
        (100, APPLY),
        (107, FINISH),
    ]);
    let binding = Bindings {
        layouts: &layouts,
        ordinary: &ordinary,
        callees: &callees,
    };
    let mut start = Effects {
        function: BEGIN,
        capabilities: &mut caps,
        abi: &mut abi,
    };
    assert!(
        lower_begin(
            &begin,
            &Bindings {
                callees: &BTreeMap::new(),
                ..binding
            },
            &mut start
        )
        .is_err()
    );
    assert!(
        lower_finish(
            &finish,
            &Bindings {
                ordinary: &BTreeMap::from([(44, KEY)]),
                ..binding
            },
            &mut start
        )
        .is_err()
    );
    assert!(
        lower_keyboard(
            &keyboard,
            &Bindings {
                ordinary: &BTreeMap::new(),
                ..binding
            },
            &mut start
        )
        .is_err()
    );
    assert!(start.abi.capabilities.is_empty());
    let begin = lower_begin(&begin, &binding, &mut start).unwrap();
    let finish = lower_finish(
        &finish,
        &binding,
        &mut Effects {
            function: FINISH,
            capabilities: &mut caps,
            abi: &mut abi,
        },
    )
    .unwrap();
    let keyboard = lower_keyboard(
        &keyboard,
        &binding,
        &mut Effects {
            function: KEYBOARD,
            capabilities: &mut caps,
            abi: &mut abi,
        },
    )
    .unwrap();
    let edit = edit_one(&mut Effects {
        function: EDIT,
        capabilities: &mut caps,
        abi: &mut abi,
    });
    let apply = apply_fixture(&mut Effects {
        function: APPLY,
        capabilities: &mut caps,
        abi: &mut abi,
    });
    c::CompilationUnit::validate_with_external_hosts(
        vec![
            driver(BEGIN, false),
            driver(FINISH, true),
            driver(KEYBOARD, false),
            begin,
            finish,
            keyboard,
            matches(),
            closest(),
            target(),
            edit,
            apply,
        ],
        ROOTS
            .into_iter()
            .zip(["begin", "finish", "keyboard"])
            .map(|(function, name)| c::Export {
                function,
                name: name.into(),
            })
            .collect(),
        profile,
        vec![
            schema(&[("model", c::Type::Record(MODEL)), ("editing", OPTION)]),
            schema(&[
                ("tasks", c::Type::Vector(c::VectorElement::Record(TASK))),
                ("next_id", U32),
                ("filter", c::Type::Enum(c::EnumId(0))),
            ]),
            schema(&[("id", U32), ("done", BOOL), ("title", OWNED)]),
            schema(&[("raw", U32)]),
            schema(&[("raw", U32)]),
        ],
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        caps,
        abi,
    )
    .unwrap()
}

fn generated(unit: &c::CompilationUnit) -> String {
    let specifiers:Vec<_> = unit.host_capabilities()[..8].iter().map(|cap| format!(
        "data:text/javascript,export function run(...args){{return globalThis.hostCall('{}',args)}}",cap.name,
    )).collect();
    let imports: Vec<_> = specifiers
        .iter()
        .enumerate()
        .map(|(i, specifier)| HostImport {
            capability: c::HostCapabilityId(i),
            specifier,
            exported_name: "run",
        })
        .collect();
    let allowed: Vec<_> = (8..unit.host_capabilities().len())
        .map(c::HostCapabilityId)
        .collect();
    backend_js::lower_unit_with_external_targets(
        unit,
        &imports,
        &[],
        None,
        CheckedExternalTargets {
            roots: &ROOTS,
            effects: &allowed,
        },
    )
    .unwrap()
    .source()
    .into()
}

#[test]
#[ignore = "requires retained unchanged TodoMVC LLBC, bindings and legacy JavaScript"]
fn unchanged_edit_callers_match_legacy_order_on_both_target_profiles() {
    let input: l::Source =
        serde_json::from_slice(&fs::read(std::env::var_os("LLBC_EDITS_ACTUAL").unwrap()).unwrap())
            .unwrap();
    let bindings = fs::read(std::env::var_os("LLBC_EDITS_BINDINGS").unwrap()).unwrap();
    let records = context(&input, &bindings);
    for profile in [c::PointerWidth::Bits64, c::PointerWidth::Bits32] {
        let mut run = Command::new("node")
            .args(["--input-type=module", "--eval", include_str!("trace.mjs")])
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        run.stdin
            .take()
            .unwrap()
            .write_all(generated(&unit(&input, &records, profile)).as_bytes())
            .unwrap();
        let result = run.wait_with_output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
    }
}
