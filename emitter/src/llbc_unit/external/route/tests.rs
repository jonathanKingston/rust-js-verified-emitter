use super::*;
use crate::{
    llbc_host_capabilities,
    scalar_core::{RecordContext, fieldless_enums, owned_text},
};
use backend_js::{CheckedExternalTargets, HostImport};
use std::{
    io::Write,
    process::{Command, Stdio},
};

const APP: c::RecordId = c::RecordId(0);
const MODEL: c::RecordId = c::RecordId(1);
const EVENT: c::RecordId = c::RecordId(2);
const FILTER: c::EnumId = c::EnumId(0);
const ROOT: c::FunctionId = c::FunctionId(0);
const ARM: c::FunctionId = c::FunctionId(1);
const ROUTE: c::FunctionId = c::FunctionId(2);
const APPLY: c::FunctionId = c::FunctionId(3);
const U32: c::Type = super::super::U32;

fn source_witness(source: &l::Source, bindings: &[u8]) -> hash_change::Sites {
    let hosts = llbc_host_capabilities::resolve(source, bindings).unwrap();
    let records = RecordContext {
        host_regions: hosts
            .into_iter()
            .map(|host| (host.declaration, host.readonly_regions))
            .collect(),
        owned_text: owned_text::Intrinsics::identify(source).unwrap(),
        enums: fieldless_enums::Enums::identify(source),
        promoted_globals: source
            .translated
            .global_decls
            .iter()
            .flatten()
            .map(|decl| (decl.def_id, decl))
            .collect(),
        ..RecordContext::default()
    };
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
            .def_id
    };
    hash_change::check(
        source,
        named("on_event"),
        6,
        hash_change::Targets {
            route: named("route"),
            render: named("apply"),
            setter: named("set_filter"),
        },
        &records,
    )
    .unwrap()
}

fn emitted(sites: &hash_change::Sites, profile: c::PointerWidth) -> String {
    let hash = c::HostCapabilityId(0);
    let equal = c::HostCapabilityId(1);
    let render = c::HostCapabilityId(2);
    let mut capabilities = vec![
        c::HostCapability {
            name: "hash".into(),
            parameters: vec![],
            result: c::Type::String,
        },
        c::HostCapability {
            name: "equal".into(),
            parameters: vec![c::Type::Str; 2],
            result: c::Type::Bool,
        },
        c::HostCapability {
            name: "render".into(),
            parameters: vec![],
            result: c::Type::Unit,
        },
    ];
    let mut abi = c::ExternalAbi {
        roots: vec![ROOT],
        capabilities: vec![],
    };
    let route = route(
        &sites.routing,
        MODEL,
        &BTreeMap::from([(sites.routing.enum_type, FILTER)]),
        &BTreeMap::from([
            (sites.routing.producer_host, hash),
            (sites.routing.comparison_hosts[0], equal),
            (sites.routing.comparison_hosts[1], equal),
        ]),
        &mut Effects {
            function: ROUTE,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    )
    .unwrap();
    let arm = clear_and_route(
        sites,
        APP,
        MODEL,
        EVENT,
        ROUTE,
        APPLY,
        &mut Effects {
            function: ARM,
            capabilities: &mut capabilities,
            abi: &mut abi,
        },
    );
    let parent = arm.parameters[0];
    let shared = c::Type::External(c::ExternalType::Record {
        record: APP,
        access: RO,
    });
    let driver = c::Function {
        parameters: vec![parent, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), parent), (c::ValueId(1), U32)],
            instructions: vec![
                instruction(
                    2,
                    c::Operation::Record {
                        record: EVENT,
                        fields: vec![c::ValueId(1)],
                    },
                ),
                instruction(
                    3,
                    c::Operation::Call {
                        function: ARM,
                        arguments: vec![c::ValueId(0), c::ValueId(2)],
                    },
                ),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    };
    // Isolate the selected arm with an independent test continuation.
    let apply = c::Function {
        parameters: vec![shared, c::Type::Bool],
        result: c::Type::Unit,
        blocks: vec![
            c::Block {
                parameters: vec![(c::ValueId(0), shared), (c::ValueId(1), c::Type::Bool)],
                instructions: vec![],
                terminator: c::Terminator::Branch {
                    condition: c::ValueId(1),
                    yes: edge(1, &[]),
                    no: edge(2, &[]),
                },
            },
            c::Block {
                parameters: vec![],
                instructions: vec![],
                terminator: c::Terminator::Trap(c::Trap::Explicit),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![host(2, render, &[])],
                terminator: c::Terminator::Return(c::ValueId(2)),
            },
        ],
    };
    let field = |name: &str, ty| c::RecordField {
        name: name.into(),
        ty,
    };
    let vec = c::Type::Vector(c::VectorElement::Record(EVENT));
    let effects: Vec<_> = abi.capabilities.iter().map(|entry| entry.id).collect();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        vec![driver, arm, route, apply],
        vec![c::Export {
            name: "route_event".into(),
            function: ROOT,
        }],
        profile,
        vec![
            c::RecordLayout {
                fields: vec![
                    field("model", c::Type::Record(MODEL)),
                    field(
                        "editing",
                        c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)),
                    ),
                ],
            },
            c::RecordLayout {
                fields: vec![
                    field("tasks", vec),
                    field("next_id", U32),
                    field("filter", c::Type::Enum(FILTER)),
                ],
            },
            c::RecordLayout {
                fields: vec![field("raw", U32)],
            },
        ],
        vec![c::EnumLayout {
            discriminants: vec![0, 1, 2],
        }],
        capabilities,
        abi,
    )
    .unwrap();
    let specifier = "data:text/javascript,export function hash(){return globalThis.hash()};export function equal(a,b){return globalThis.equal(a,b)};export function render(){globalThis.render()}";
    let imports = [(hash, "hash"), (equal, "equal"), (render, "render")].map(
        |(capability, exported_name)| HostImport {
            capability,
            specifier,
            exported_name,
        },
    );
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

#[test]
#[ignore = "requires the unchanged TodoMVC Charon artifact and checked host table"]
fn unchanged_route_clears_before_capturing_and_keeps_original_model() {
    let original = std::env::var_os("LLBC_HASHCHANGE_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_HASHCHANGE_BINDINGS").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(original).unwrap()).unwrap();
    let sites = source_witness(&source, &std::fs::read(bindings).unwrap());
    let js = emitted(&sites, source.translated.pointer_width().unwrap());
    let script = r#"
        import assert from 'node:assert/strict';
        let source = '';
        for await (const chunk of process.stdin) source += chunk;
        const {route_event: run} = await import('data:text/javascript,' + encodeURIComponent(source));
        for (const mode of ['active', 'completed', 'default', 'replace', 'model', 'hash', 'early', 'late', 'setter']) {
            const trace = [];
            const failure = new Error(mode);
            let editing = {value: 42};
            let started = false;
            let tag = 0;
            const model = {
                tasks: [], next_id: 0,
                get filter() {return tag;},
                set filter(value) {
                    trace.push('filter:' + value);
                    if (mode === 'setter') throw failure;
                    tag = value;
                },
            };
            const next = {tasks: [], next_id: 7, filter: 0};
            let current = model;
            const app = {
                get model() {
                    if (started) {
                        trace.push('capture');
                        if (mode === 'model') throw failure;
                    }
                    return current;
                },
                get editing() {return editing;},
                set editing(value) {started = true; trace.push('clear'); editing = value;},
            };
            globalThis.hash = () => {
                trace.push('hash');
                if (mode === 'hash') throw failure;
                if (mode === 'replace') current = next;
                return mode === 'completed' ? '#/completed'
                    : mode === 'default' || mode === 'late' ? '#/' : '#/active';
            };
            globalThis.equal = (a,b) => {
                trace.push('compare:' + b);
                if (mode === 'early' || (mode === 'late' && b === '#/completed')) throw failure;
                return a === b;
            };
            globalThis.render = () => {trace.push('continue');};
            if (['model','hash','early','late','setter'].includes(mode)) {
                assert.throws(() => run(app, 42), error => error === failure);
            } else {
                run(app, 42);
            }
            assert.equal(editing, null);
            const capture = ['clear', 'capture'];
            const hash = [...capture, 'hash'];
            const first = [...hash, 'compare:#/active'];
            const second = [...first, 'compare:#/completed'];
            if (mode === 'model') assert.deepEqual(trace, capture);
            else if (mode === 'hash') assert.deepEqual(trace, hash);
            else if (mode === 'early') assert.deepEqual(trace, first);
            else if (mode === 'late') assert.deepEqual(trace, second);
            else if (mode === 'setter') assert.deepEqual(trace, [...first, 'filter:1']);
            else {
                const value = mode === 'default' ? 0 : mode === 'completed' ? 2 : 1;
                assert.deepEqual(trace, [...(value === 1 ? first : second), 'filter:' + value, 'continue']);
                assert.equal(tag, value);
                assert.equal(next.filter, 0);
            }
        }
    "#;
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", script])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(js.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}
