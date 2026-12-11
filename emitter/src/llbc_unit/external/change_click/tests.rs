use super::*;
use crate::{
    llbc_host_capabilities,
    llbc_unit::external::{indexed_removal, set_all, word},
    scalar_core::{owned_text, vectors::bounded_map},
};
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

const CHANGE: c::FunctionId = c::FunctionId(2);
const CLICK: c::FunctionId = c::FunctionId(3);
const CLOSEST: c::FunctionId = c::FunctionId(4);
const MATCHES: c::FunctionId = c::FunctionId(5);
const TARGET_ID: c::FunctionId = c::FunctionId(6);
const SET_ALL: c::FunctionId = c::FunctionId(7);
const CLEAR: c::FunctionId = c::FunctionId(8);
const BY_ID: c::FunctionId = c::FunctionId(9);
const TOGGLE: c::FunctionId = c::FunctionId(10);
const REMOVE: c::FunctionId = c::FunctionId(11);
const APPLY_FN: c::FunctionId = c::FunctionId(12);
const ROOTS: [c::FunctionId; 2] = [c::FunctionId(0), c::FunctionId(1)];

const CLOSEST_HOST: c::HostCapabilityId = c::HostCapabilityId(0);
const ID_HOST: c::HostCapabilityId = c::HostCapabilityId(1);
const CHECKED_HOST: c::HostCapabilityId = c::HostCapabilityId(2);
const SAVE_HOST: c::HostCapabilityId = c::HostCapabilityId(3);
const RENDER_HOST: c::HostCapabilityId = c::HostCapabilityId(4);

const CHANGE_AUTH: Authority = Authority {
    caller: 104,
    app: 17,
    event: 7,
    model_field: 0,
    closest: 73,
    matches: 102,
    target: 101,
    apply: 100,
    id_change: 115,
    primary: 121,
    by_id: 116,
};
const CLICK_AUTH: Authority = Authority {
    caller: 105,
    primary: 122,
    by_id: 117,
    ..CHANGE_AUTH
};
const STR: c::Type = c::Type::Str;
const EVENT_TY: c::Type = c::Type::Record(EVENT);
const ELEMENT_TY: c::Type = c::Type::Record(ELEMENT);
const OPTIONAL_ELEMENT: c::Type = c::Type::OptionalRecord(ELEMENT);

fn use_effects<'a>(
    function: c::FunctionId,
    capabilities: &'a mut Vec<c::HostCapability>,
    abi: &'a mut c::ExternalAbi,
) -> Effects<'a> {
    Effects {
        function,
        capabilities,
        abi,
    }
}

fn actual() -> l::Source {
    serde_json::from_slice(
        &fs::read(std::env::var_os("LLBC_CHANGE_CLICK_ACTUAL").unwrap()).unwrap(),
    )
    .unwrap()
}

fn context<'a>(input: &'a l::Source, bindings: &[u8]) -> RecordContext<'a> {
    let option = l::option_schema::identify(input).unwrap();
    let mut records = RecordContext {
        option_declaration: input
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        owned_text: owned_text::Intrinsics::identify(input).unwrap(),
        promoted_globals: input
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        shared_profile: Some(input.translated.pointer_width().unwrap()),
        host_regions: llbc_host_capabilities::resolve(input, bindings)
            .unwrap()
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    for id in [CHANGE_AUTH.closest, 64, 66] {
        let decl = input.translated.fun_decls[id].as_ref().unwrap();
        records.readonly_host_leaves.insert(
            id,
            readonly_host_leaf::check(input, decl, &records).unwrap(),
        );
    }
    records
}

fn capability(name: &str, parameters: &[c::Type], result: c::Type) -> c::HostCapability {
    c::HostCapability {
        name: name.into(),
        parameters: parameters.to_vec(),
        result,
    }
}

fn block(
    start: usize,
    types: &[c::Type],
    instructions: Vec<c::Instruction>,
    terminator: c::Terminator,
) -> c::Block {
    c::Block {
        parameters: params(start, types),
        instructions,
        terminator,
    }
}

fn result(value: usize) -> c::Terminator {
    c::Terminator::Return(c::ValueId(value))
}

fn cond(value: usize, yes: c::Edge, no: c::Edge) -> c::Terminator {
    c::Terminator::Branch {
        condition: c::ValueId(value),
        yes,
        no,
    }
}

fn function(parameters: &[c::Type], result: c::Type, blocks: Vec<c::Block>) -> c::Function {
    c::Function {
        parameters: parameters.to_vec(),
        result,
        blocks,
    }
}

fn handle(id: usize, value: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::RecordField {
            record: c::ValueId(value),
            field: 0,
        },
    )
}

fn record(id: usize, record: c::RecordId, value: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Record {
            record,
            fields: vec![c::ValueId(value)],
        },
    )
}

fn boolean(id: usize, value: bool) -> c::Instruction {
    instruction(id, c::Operation::Literal(c::Value::Bool(value)))
}

fn is_nonzero(id: usize, value: usize, zero: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Compare {
            ty: U32,
            op: c::Comparison::NotEqual,
            left: c::ValueId(value),
            right: c::ValueId(zero),
        },
    )
}

fn driver(arm: c::FunctionId) -> c::Function {
    let input = [external(APP, RW), U32];
    function(
        &input,
        UNIT,
        vec![block(
            0,
            &input,
            vec![record(2, EVENT, 1), call(3, arm, &[0, 2])],
            result(3),
        )],
    )
}

// These fixtures provide the ordinary typed helper signatures. Their source
// authentication is exercised by Checked and the existing leaf/observer tests.
fn closest() -> c::Function {
    let signature = [EVENT_TY, STR];
    function(
        &signature,
        OPTIONAL_ELEMENT,
        vec![
            block(
                0,
                &signature,
                vec![
                    handle(2, 0),
                    host(3, CLOSEST_HOST, &[2, 1]),
                    word(4, 0),
                    is_nonzero(5, 3, 4),
                ],
                cond(5, edge(1, &[3]), edge(2, &[])),
            ),
            block(
                6,
                &[U32],
                vec![
                    record(7, ELEMENT, 6),
                    instruction(8, c::Operation::OptionalRecordSome(c::ValueId(7))),
                ],
                result(8),
            ),
            block(
                0,
                &[],
                vec![instruction(9, c::Operation::OptionalRecordNone(ELEMENT))],
                result(9),
            ),
        ],
    )
}

fn matches() -> c::Function {
    let signature = [EVENT_TY, STR];
    function(
        &signature,
        BOOL,
        vec![
            block(
                0,
                &signature,
                vec![call(2, CLOSEST, &[0, 1])],
                c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(2),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            ),
            block(3, &[ELEMENT_TY], vec![boolean(4, true)], result(4)),
            block(0, &[], vec![boolean(5, false)], result(5)),
        ],
    )
}

fn target_id(selector: &str) -> c::Function {
    function(
        &[EVENT_TY],
        c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
        vec![
            block(
                0,
                &[EVENT_TY],
                vec![text(1, selector), call(2, CLOSEST, &[0, 1])],
                c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(2),
                    some: edge(1, &[]),
                    none: edge(3, &[]),
                },
            ),
            block(
                3,
                &[ELEMENT_TY],
                vec![
                    handle(4, 3),
                    host(5, ID_HOST, &[4]),
                    word(6, 0),
                    is_nonzero(7, 5, 6),
                ],
                cond(7, edge(2, &[5]), edge(3, &[])),
            ),
            block(
                8,
                &[U32],
                vec![instruction(9, c::Operation::OptionSome(c::ValueId(8)))],
                result(9),
            ),
            block(
                0,
                &[],
                vec![instruction(
                    10,
                    c::Operation::OptionNone(c::OptionPayload::UInt(c::UInt::U32)),
                )],
                result(10),
            ),
        ],
    )
}

fn apply_stub(effects: &mut Effects<'_>) -> c::Function {
    let app = external(APP, RO);
    let capture = effects.add(
        "apply_model",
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
        "apply_editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: APP,
            field: 1,
            access: RO,
        },
        &[app],
        c::Type::External(c::ExternalType::OptionalU32Observation {
            record: APP,
            field: 1,
        }),
    );
    function(
        &[app, BOOL],
        UNIT,
        vec![
            block(
                0,
                &[app, BOOL],
                vec![],
                cond(1, edge(1, &[0]), edge(2, &[0])),
            ),
            block(
                2,
                &[app],
                vec![host(3, capture, &[2]), host(4, SAVE_HOST, &[])],
                c::Terminator::Jump(edge(2, &[2])),
            ),
            block(
                5,
                &[app],
                vec![
                    host(6, capture, &[5]),
                    host(7, editing, &[5]),
                    host(8, RENDER_HOST, &[]),
                ],
                result(8),
            ),
        ],
    )
}

fn layout(fields: &[(&str, c::Type)]) -> c::RecordLayout {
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

fn build(
    input: &l::Source,
    records: &RecordContext<'_>,
    profile: c::PointerWidth,
) -> c::CompilationUnit {
    let change = Checked::verify_change(input, records, CHANGE_AUTH, 66).unwrap();
    let click = Checked::verify_click(input, records, CLICK_AUTH).unwrap();
    let Schedule::Change { schedule, .. } = &change.schedule else {
        unreachable!()
    };
    let selector = &schedule.one.target_selector;
    let Schedule::Click(click_schedule) = &click.schedule else {
        unreachable!()
    };
    assert_eq!(selector, &click_schedule.destroy.target_selector);
    let source_set = bounded_map::set_all::check(input, CHANGE_AUTH.primary).unwrap();
    let source_clear = bounded_map::indexed_removal::clear(input, CLICK_AUTH.primary).unwrap();
    let source_id =
        bounded_map::indexed_removal::change::change(input, CHANGE_AUTH.id_change).unwrap();
    let wrapper = |auth: Authority, removes| {
        bounded_map::indexed_removal::change::wrapper(input, auth.by_id, &source_id, removes)
            .unwrap()
    };
    let layouts = BTreeMap::from([
        (17, APP),
        (22, MODEL),
        (source_id.task, TASK),
        (7, EVENT),
        (6, ELEMENT),
    ]);
    let callees = BTreeMap::from([
        (73, CLOSEST),
        (102, MATCHES),
        (101, TARGET_ID),
        (100, APPLY_FN),
        (121, SET_ALL),
        (122, CLEAR),
        (116, TOGGLE),
        (117, REMOVE),
    ]);
    let mut caps = vec![
        capability("dom_closest", &[U32, STR], U32),
        capability("dom_get_id", &[U32], U32),
        capability("dom_checked", &[U32], BOOL),
        capability("test_persist", &[], UNIT),
        capability("test_render", &[], UNIT),
    ];
    let mut abi = c::ExternalAbi {
        roots: ROOTS.to_vec(),
        capabilities: vec![],
    };
    let ordinary = BTreeMap::from([(42, CHECKED_HOST)]);
    let mut effects = use_effects(CHANGE, &mut caps, &mut abi);
    assert!(lower(&change, &layouts, &ordinary, &BTreeMap::new(), &mut effects).is_err());
    assert!(lower(&change, &layouts, &BTreeMap::new(), &callees, &mut effects).is_err());
    assert!(
        lower(
            &change,
            &layouts,
            &BTreeMap::from([(42, ID_HOST)]),
            &callees,
            &mut effects
        )
        .is_err()
    );
    let mut wrong_layouts = layouts.clone();
    wrong_layouts.remove(&6);
    assert!(lower(&change, &wrong_layouts, &ordinary, &callees, &mut effects).is_err());
    assert!(effects.abi.capabilities.is_empty());
    let change = lower(&change, &layouts, &ordinary, &callees, &mut effects).unwrap();
    let click = lower(
        &click,
        &layouts,
        &ordinary,
        &callees,
        &mut use_effects(CLICK, &mut caps, &mut abi),
    )
    .unwrap();
    let set_all = set_all::lower(
        &source_set,
        &layouts,
        &mut use_effects(SET_ALL, &mut caps, &mut abi),
    )
    .unwrap();
    let clear = indexed_removal::lower_clear(
        &source_clear,
        &layouts,
        &mut use_effects(CLEAR, &mut caps, &mut abi),
    )
    .unwrap();
    let by_id = indexed_removal::lower_change(
        &source_id,
        &layouts,
        U32,
        &mut use_effects(BY_ID, &mut caps, &mut abi),
    )
    .unwrap();
    let apply = apply_stub(&mut use_effects(APPLY_FN, &mut caps, &mut abi));
    let functions = vec![
        driver(CHANGE),
        driver(CLICK),
        change,
        click,
        closest(),
        matches(),
        target_id(selector),
        set_all,
        clear,
        by_id,
        indexed_removal::lower_wrapper(&wrapper(CHANGE_AUTH, false), MODEL, BY_ID, U32),
        indexed_removal::lower_wrapper(&wrapper(CLICK_AUTH, true), MODEL, BY_ID, U32),
        apply,
    ];
    let layouts = vec![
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
        layout(&[("id", U32), ("done", BOOL), ("title", c::Type::String)]),
        layout(&[("raw", U32)]),
        layout(&[("raw", U32)]),
    ];
    c::CompilationUnit::validate_with_external_hosts(
        functions,
        ROOTS
            .into_iter()
            .zip(["change", "click"])
            .map(|(function, name)| c::Export {
                function,
                name: name.into(),
            })
            .collect(),
        profile,
        layouts,
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        caps,
        abi,
    )
    .unwrap()
}

fn generated(unit: &c::CompilationUnit) -> String {
    let specifiers: Vec<_> = unit.host_capabilities()[..5].iter().map(|cap| {
        format!("data:text/javascript,export function run(...args){{return globalThis.hostCall('{}',args)}}",cap.name)
    }).collect();
    let imports: Vec<_> = specifiers
        .iter()
        .enumerate()
        .map(|(i, specifier)| HostImport {
            capability: c::HostCapabilityId(i),
            specifier,
            exported_name: "run",
        })
        .collect();
    let allowed: Vec<_> = (5..unit.host_capabilities().len())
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

#[derive(Default)]
struct Misses(Vec<String>);

impl c::Host for Misses {
    fn call(
        &mut self,
        capability: &c::HostCapability,
        arguments: &[c::Value],
    ) -> std::result::Result<c::Value, c::HostFailure> {
        assert_eq!(capability.name, "dom_closest");
        let [
            c::Value::UInt {
                ty: c::UInt::U32,
                value: 7,
            },
            c::Value::Str(selector),
        ] = arguments
        else {
            panic!("expected the original handle and a checked selector");
        };
        self.0.push(selector.to_string());
        Ok(c::Value::UInt {
            ty: c::UInt::U32,
            value: 0,
        })
    }
}

fn reference_selector_misses(unit: &c::CompilationUnit) {
    for (arm, expected) in ROOTS
        .into_iter()
        .zip([[".toggle-all", ".toggle"], [".clear-completed", ".destroy"]])
    {
        let mut host = Misses::default();
        let app = c::Value::External(c::ExternalHandle::new(
            c::ExternalType::Record {
                record: APP,
                access: RW,
            },
            0,
        ));
        let result = unit.execute_with_host(
            arm,
            &[
                app,
                c::Value::UInt {
                    ty: c::UInt::U32,
                    value: 7,
                },
            ],
            150,
            &mut unit.record_storage(),
            &mut host,
        );
        assert_eq!(result, Ok(c::Value::Unit));
        assert_eq!(host.0, expected);
    }
}

#[test]
#[ignore = "requires retained original TodoMVC LLBC, bindings, and legacy JavaScript"]
fn original_change_click_lowering_matches_ordered_legacy_traces() {
    let input = actual();
    let bindings = fs::read(std::env::var_os("LLBC_CHANGE_CLICK_BINDINGS").unwrap()).unwrap();
    let records = context(&input, &bindings);
    for profile in [c::PointerWidth::Bits64, c::PointerWidth::Bits32] {
        let unit = build(&input, &records, profile);
        reference_selector_misses(&unit);
        let mut run = Command::new("node")
            .args(["--input-type=module", "--eval", include_str!("trace.mjs")])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        run.stdin
            .take()
            .unwrap()
            .write_all(generated(&unit).as_bytes())
            .unwrap();
        let status = run.wait_with_output().unwrap();
        assert!(
            status.status.success(),
            "{}",
            String::from_utf8_lossy(&status.stderr)
        );
    }
}
