use super::*;
use crate::scalar_core::{
    host_calls::HostSignature,
    render_header::{FilterArm, Filters, Hosts, Required, Site, Target},
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    ffi::OsStr,
    io::Write,
    process::{Command, Stdio},
};

const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const TASK: c::RecordId = c::RecordId(2);
const ELEMENT: c::RecordId = c::RecordId(3);
const ROOT: c::FunctionId = c::FunctionId(0);
const HEADER: c::FunctionId = c::FunctionId(1);
const REQUIRED: c::FunctionId = c::FunctionId(2);
const OPTIONAL: c::FunctionId = c::FunctionId(3);
const ROWS: c::FunctionId = c::FunctionId(4);
const FILTER: c::EnumId = c::EnumId(0);
const DECLARED_ELEMENT: l::Id = 6;

const APP_REF: c::Type = c::Type::External(c::ExternalType::Record {
    record: APP,
    access: super::super::RW,
});
const MODEL_REF: c::Type = c::Type::External(c::ExternalType::Record {
    record: MODEL,
    access: super::super::RO,
});
const EDITING: c::Type = c::Type::External(c::ExternalType::OptionalU32Observation {
    record: APP,
    field: 1,
});
const OBSERVED_FILTER: c::Type = c::Type::External(c::ExternalType::DataObservation {
    record: MODEL,
    field: 2,
});
const DETACHED_ROWS: c::Type = c::Type::External(c::ExternalType::DetachedVector { element: TASK });
const ELEMENT_TYPE: c::Type = c::Type::Record(ELEMENT);
const OPTIONAL_TYPE: c::Type = c::Type::OptionalRecord(ELEMENT);

const HOSTS: Hosts = Hosts {
    query: 27,
    hidden: 41,
    checked: 43,
    number_text: 32,
    text: 31,
    set_attribute: 38,
    first_child: 35,
};
const QUERY: c::HostCapabilityId = c::HostCapabilityId(0);
const CONTINUE: c::HostCapabilityId = c::HostCapabilityId(7);

fn site(statement: l::Id, declaration: l::Id) -> Site {
    Site {
        statement,
        declaration,
    }
}

fn witness() -> Header<'static> {
    let target = |selector, lookup, statement, declaration, host| Target {
        selector,
        lookup: site(lookup, 128),
        call: site(statement, declaration),
        host,
    };
    Header {
        view: site(4381, 124),
        hidden: [
            target("#main", 4411, 4429, 65, 41),
            target("#footer", 4456, 4474, 65, 41),
            target(".clear-completed", 4501, 4525, 65, 41),
        ],
        toggle: target(".toggle-all", 4552, 4580, 67, 43),
        number: target(".todo-count strong", 4607, 4625, 56, 32),
        suffix: target(".todo-count span", 4671, 4689, 55, 31),
        singular: " item left",
        plural: " items left",
        filters: Filters {
            call: site(4711, 136),
            arms: [
                FilterArm {
                    tag: 0,
                    selector: "a[href='#/']",
                    call: site(4324, 135),
                },
                FilterArm {
                    tag: 1,
                    selector: "a[href='#/active']",
                    call: site(4340, 135),
                },
                FilterArm {
                    tag: 2,
                    selector: "a[href='#/completed']",
                    call: site(4356, 135),
                },
            ],
            required: site(4178, 128),
            set_attribute_host: HOSTS.set_attribute,
            selected: [("class", "selected"), ("aria-current", "page")],
            unselected: [("class", ""), ("aria-current", "false")],
        },
        list: target(".todo-list", 4733, 4753, 59, 35),
        required: Required {
            declaration: 128,
            query_wrapper: 21,
            query_host: 27,
            optional_helper: 20,
            missing_message: "Missing TodoMVC element",
        },
        element: DECLARED_ELEMENT,
        page_local: 3,
        list_local: 53,
        child_local: 56,
        cursor_local: 58,
        row_loop_site: 4876,
    }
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

fn targets(
    source: &Header<'_>,
) -> (
    Vec<c::HostCapability>,
    RecordContext<'static>,
    BTreeMap<l::Id, CallSignature>,
) {
    let parameters = [
        (
            source.required.query_host,
            "dom_query",
            vec![U32, c::Type::Str],
            U32,
        ),
        (
            source.hidden[0].host,
            "dom_hidden",
            vec![U32, c::Type::Bool],
            c::Type::Unit,
        ),
        (
            source.toggle.host,
            "dom_set_checked",
            vec![U32, c::Type::Bool],
            c::Type::Unit,
        ),
        (
            source.number.host,
            "dom_number_text",
            vec![U32, U32],
            c::Type::Unit,
        ),
        (
            source.suffix.host,
            "dom_text",
            vec![U32, c::Type::Str],
            c::Type::Unit,
        ),
        (
            source.filters.set_attribute_host,
            "dom_attribute",
            vec![U32, c::Type::Str, c::Type::Str],
            c::Type::Unit,
        ),
        (source.list.host, "dom_first_child", vec![U32], U32),
        (
            usize::MAX,
            "rows_consumer",
            vec![U32, U32, c::Type::Bool, c::Type::Bool],
            c::Type::Unit,
        ),
    ];
    let mut records = RecordContext {
        ids: [(source.element, ELEMENT)].into(),
        layouts: vec![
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
                ("filter", c::Type::Enum(FILTER)),
            ]),
            layout(&[
                ("id", U32),
                ("done", c::Type::Bool),
                ("title", c::Type::String),
            ]),
            layout(&[("raw", U32)]),
        ],
        ..RecordContext::default()
    };
    let capabilities = parameters
        .into_iter()
        .enumerate()
        .map(|(i, (decl, name, parameters, result))| {
            assert!(
                records
                    .host_signatures
                    .insert(
                        decl,
                        HostSignature {
                            capability: c::HostCapabilityId(i),
                            parameters: parameters.clone(),
                            result,
                        }
                    )
                    .is_none()
            );
            c::HostCapability {
                name: name.into(),
                parameters,
                result,
            }
        })
        .collect();
    let calls = [
        (
            source.required.declaration,
            CallSignature {
                function: REQUIRED,
                parameters: vec![c::Type::Str],
                result: ELEMENT_TYPE,
            },
        ),
        (
            source.required.optional_helper,
            CallSignature {
                function: OPTIONAL,
                parameters: vec![U32],
                result: OPTIONAL_TYPE,
            },
        ),
    ]
    .into();
    (capabilities, records, calls)
}

fn cfg(parameters: Vec<c::Type>, result: c::Type, blocks: Vec<c::Block>) -> c::Function {
    c::Function {
        parameters,
        result,
        blocks,
    }
}

fn block(
    start: usize,
    types: &[c::Type],
    instructions: Vec<c::Instruction>,
    term: c::Terminator,
) -> c::Block {
    c::Block {
        parameters: types
            .iter()
            .copied()
            .enumerate()
            .map(|(index, ty)| (c::ValueId(start + index), ty))
            .collect(),
        instructions,
        terminator: term,
    }
}

fn call(id: usize, f: c::FunctionId, args: &[usize]) -> c::Instruction {
    instruction(
        id,
        c::Operation::Call {
            function: f,
            arguments: args.iter().copied().map(c::ValueId).collect(),
        },
    )
}

fn eq(id: usize, left: usize, right: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::Compare {
            ty: U32,
            op: c::Comparison::Equal,
            left: c::ValueId(left),
            right: c::ValueId(right),
        },
    )
}

fn raw(id: usize, element: usize) -> c::Instruction {
    instruction(
        id,
        c::Operation::RecordField {
            record: c::ValueId(element),
            field: 0,
        },
    )
}

fn ret(value: usize) -> c::Terminator {
    c::Terminator::Return(c::ValueId(value))
}

// Independent consumers reproduce the witnessed query/zero semantics in this
// isolated target test. Real components bind the ordinary LLBC functions.
fn required() -> c::Function {
    cfg(
        vec![c::Type::Str],
        ELEMENT_TYPE,
        vec![
            block(
                0,
                &[c::Type::Str],
                vec![word(1, 0), host(2, QUERY, &[1, 0]), call(3, OPTIONAL, &[2])],
                c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(3),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            ),
            block(4, &[ELEMENT_TYPE], vec![], ret(4)),
            block(0, &[], vec![], c::Terminator::Trap(c::Trap::Explicit)),
        ],
    )
}

fn optional() -> c::Function {
    cfg(
        vec![U32],
        OPTIONAL_TYPE,
        vec![
            block(
                0,
                &[U32],
                vec![word(1, 0), eq(2, 0, 1)],
                branch(2, edge(1, &[]), edge(2, &[0])),
            ),
            block(
                0,
                &[],
                vec![instruction(3, c::Operation::OptionalRecordNone(ELEMENT))],
                ret(3),
            ),
            block(
                4,
                &[U32],
                vec![
                    instruction(
                        5,
                        c::Operation::Record {
                            record: ELEMENT,
                            fields: vec![c::ValueId(4)],
                        },
                    ),
                    instruction(6, c::Operation::OptionalRecordSome(c::ValueId(5))),
                ],
                ret(6),
            ),
        ],
    )
}

fn emitted(profile: c::PointerWidth, source: &Header<'_>) -> String {
    let (mut capabilities, records, calls) = targets(source);
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let header = lower(
        source,
        [U32, U32, OBSERVED_FILTER, DETACHED_ROWS, EDITING],
        ROWS,
        &calls,
        &records,
        &mut Effects {
            function: HEADER,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    )
    .unwrap();
    let mut fixture = Effects {
        function: ROOT,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let model = fixture.add(
        "model",
        c::ExternalEffect::CaptureRecord {
            record: APP,
            field: 0,
            parent_access: super::super::RW,
            access: super::super::RO,
        },
        &[APP_REF],
        MODEL_REF,
    );
    let filter = fixture.add(
        "filter",
        c::ExternalEffect::ReadDataField {
            record: MODEL,
            field: 2,
            access: super::super::RO,
        },
        &[MODEL_REF],
        OBSERVED_FILTER,
    );
    let rows = fixture.add(
        "empty_rows",
        c::ExternalEffect::EmptyDetachedVector { element: TASK },
        &[],
        DETACHED_ROWS,
    );
    let editing = fixture.add(
        "editing",
        c::ExternalEffect::ReadOptionalU32Field {
            record: APP,
            field: 1,
            access: super::super::RW,
        },
        &[APP_REF],
        EDITING,
    );
    let root = cfg(
        vec![APP_REF, U32, U32],
        c::Type::Unit,
        vec![block(
            0,
            &[APP_REF, U32, U32],
            vec![
                host(3, model, &[0]),
                host(4, filter, &[3]),
                host(5, rows, &[]),
                host(6, editing, &[0]),
                call(7, HEADER, &[1, 2, 4, 5, 6]),
            ],
            ret(7),
        )],
    );
    let mut observe = Effects {
        function: ROWS,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let is_null = observe.add(
        "observe_editing",
        c::ExternalEffect::IsNullOptionalU32 {
            record: APP,
            field: 1,
        },
        &[EDITING],
        c::Type::Bool,
    );
    let nonempty = observe.add(
        "observe_rows",
        c::ExternalEffect::DetachedU32BelowLength { element: TASK },
        &[DETACHED_ROWS, U32],
        c::Type::Bool,
    );
    let consumer = cfg(
        vec![ELEMENT_TYPE, OPTIONAL_TYPE, DETACHED_ROWS, EDITING],
        c::Type::Unit,
        vec![
            block(
                0,
                &[ELEMENT_TYPE, OPTIONAL_TYPE, DETACHED_ROWS, EDITING],
                vec![
                    raw(4, 0),
                    host(5, is_null, &[3]),
                    word(6, 0),
                    host(7, nonempty, &[2, 6]),
                ],
                c::Terminator::MatchOptionalRecord {
                    option: c::ValueId(1),
                    some: edge(1, &[4, 5, 7]),
                    none: edge(2, &[4, 5, 7]),
                },
            ),
            block(
                8,
                &[ELEMENT_TYPE, U32, c::Type::Bool, c::Type::Bool],
                vec![raw(12, 8), host(13, CONTINUE, &[9, 12, 10, 11])],
                ret(13),
            ),
            block(
                14,
                &[U32, c::Type::Bool, c::Type::Bool],
                vec![word(17, 0), host(18, CONTINUE, &[14, 17, 15, 16])],
                ret(18),
            ),
        ],
    );
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let specifier = "data:text/javascript,".to_owned()
        + &capabilities
            .iter()
            .take(8)
            .map(|host| {
                format!(
                    "export const {0}=(...args)=>globalThis.probe('{0}',...args);",
                    host.name
                )
            })
            .collect::<String>();
    let imports: Vec<_> = capabilities
        .iter()
        .take(8)
        .enumerate()
        .map(|(id, host)| HostImport {
            capability: c::HostCapabilityId(id),
            specifier: &specifier,
            exported_name: &host.name,
        })
        .collect();
    // Keep import references stable while the validated unit owns its own signatures.
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![root, header, required(), optional(), consumer],
        vec![c::Export {
            name: "test_header".into(),
            function: ROOT,
        }],
        profile,
        records.layouts,
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        capabilities.clone(),
        abi,
    )
    .unwrap();
    backend_js::lower_unit_with_external_targets(
        &unit,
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

fn run_node(js: &str, legacy: Option<&OsStr>) {
    let mut node = Command::new("node");
    if let Some(legacy) = legacy {
        node.env("LLBC_RENDER_HEADER_LEGACY", legacy);
    } else {
        node.env_remove("LLBC_RENDER_HEADER_LEGACY");
    }
    let mut node = node
        .args(["--input-type=module", "-e", include_str!("oracle.mjs")])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin.take().unwrap().write_all(js.as_bytes()).unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}

#[test]
fn live_render_header_generated_host_and_handoff_order() {
    for profile in [c::PointerWidth::Bits32, c::PointerWidth::Bits64] {
        run_node(&emitted(profile, &witness()), None);
    }
}

#[test]
fn live_render_header_refuses_mismatched_checked_metadata() {
    let source = witness();
    let (mut capabilities, mut records, mut calls) = targets(&source);
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let mut effects = Effects {
        function: HEADER,
        capabilities: &mut capabilities,
        abi: &mut abi,
    };
    let params = [U32, U32, OBSERVED_FILTER, DETACHED_ROWS, EDITING];
    let optional = calls.get_mut(&source.required.optional_helper).unwrap();
    optional.result = ELEMENT_TYPE;
    assert_eq!(
        lower(&source, params, ROWS, &calls, &records, &mut effects).unwrap_err(),
        "render header checked helper signature mismatch"
    );
    calls
        .get_mut(&source.required.optional_helper)
        .unwrap()
        .result = OPTIONAL_TYPE;
    let first = records.host_signatures.remove(&source.list.host).unwrap();
    assert_eq!(
        lower(&source, params, ROWS, &calls, &records, &mut effects).unwrap_err(),
        "render header missing its original approved host"
    );
    records.host_signatures.insert(source.list.host, first);
    let mut wrong = params;
    wrong[2] = c::Type::Enum(FILTER);
    assert_eq!(
        lower(&source, wrong, ROWS, &calls, &records, &mut effects).unwrap_err(),
        "render header requires the original View continuation parameters"
    );
    assert!(abi.capabilities.is_empty());
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC, authorized bindings and scoped legacy renderer"]
fn live_render_header_exact_source_matches_legacy_traces() {
    use crate::scalar_core::{
        fieldless_enums::Enums,
        optional_drops, owned_text, render_header,
        vectors::{self, bounded_map::live_view::certify},
    };
    let bytes = std::fs::read(std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap()).unwrap();
    let bindings = std::fs::read(std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap()).unwrap();
    let source: l::Source = serde_json::from_slice(&bytes).unwrap();
    let host_source = serde_json::from_slice(&bytes).unwrap();
    let resolved = llbc_emit_js::llbc_host_capabilities::resolve(&host_source, &bindings).unwrap();
    let authority = |symbol| {
        resolved
            .iter()
            .find(|capability| capability.symbol == symbol)
            .unwrap()
            .declaration
    };
    let hosts = Hosts {
        query: authority("dom_query"),
        hidden: authority("dom_hidden"),
        checked: authority("dom_set_checked"),
        number_text: authority("dom_number_text"),
        text: authority("dom_text"),
        set_attribute: authority("dom_attribute"),
        first_child: authority("dom_first_child"),
    };
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
    };
    let option = l::option_schema::identify(&source).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let records = RecordContext {
        host_regions: resolved
            .iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        shared_profile: Some(profile),
        enums: Enums::identify(&source),
        owned_text: owned_text::Intrinsics::identify(&source).unwrap(),
        vectors: vectors::Intrinsics::identify(&source).unwrap(),
        option_declaration: source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| Some(decl.def_id) == option),
        option_drops: optional_drops::Intrinsics::identify(&source, option).unwrap(),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let view = certify(&source, named("view")).unwrap();
    let actual = render_header::check(&source, named("render"), &view, &records, &hosts).unwrap();
    assert_eq!(actual, witness());
    let legacy = std::env::var_os("LLBC_RENDER_HEADER_LEGACY").unwrap();
    run_node(&emitted(profile, &actual), Some(&legacy));
}
