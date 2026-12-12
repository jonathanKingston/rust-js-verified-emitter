//! Exercise the otherwise private storage and required-element helpers from
//! the unchanged revised TodoMVC extraction, through the shared target.
use super::*;
use c::{
    Block, BlockId, Edge, Export, Function, Instruction, Operation, Terminator, Type, Value,
    ValueId,
};
use serde_json::{Value as Json, json};
use std::{fmt::Write as _, fs, process::Command};

const COUNT: Type = Type::UInt(c::UInt::U32);
const SELECTOR: &str = "#élément-📝";

fn read(name: &str) -> Vec<u8> {
    fs::read(std::env::var_os(name).unwrap()).unwrap()
}

fn lower(
    document: &Json,
    bindings: &[u8],
) -> Result<(
    Program,
    Vec<c::HostCapability>,
    HostTargets,
    c::PointerWidth,
)> {
    let source: l::Source = serde_json::from_value(document.clone()).unwrap();
    let profile = source.translated.pointer_width()?;
    let hosts = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let (program, capabilities, targets) = lower_hosted(
        &source,
        &["storage".into(), "required".into()],
        profile,
        &hosts,
        true,
    )?;
    Ok((program, capabilities, targets, profile))
}

fn function_body<'a>(document: &'a mut Json, path: &[&str]) -> &'a mut Vec<Json> {
    document["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|decl| {
            decl["item_meta"]["name"].as_array().is_some_and(|parts| {
                parts
                    .iter()
                    .map(|part| part["Ident"][0].as_str())
                    .eq(path.iter().copied().map(Some))
            })
        })
        .unwrap()["body"]["Structured"]["body"]["statements"]
        .as_array_mut()
        .unwrap()
}

fn inst(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}

fn edge(target: usize) -> Edge {
    Edge {
        target: BlockId(target),
        arguments: vec![],
    }
}

fn close(
    (mut program, capabilities, targets, profile): (
        Program,
        Vec<c::HostCapability>,
        HostTargets,
        c::PointerWidth,
    ),
) -> (c::CompilationUnit, HostTargets) {
    let Type::OptionalRecord(storage) = program.functions[0].result else {
        panic!("expected private Option<Storage>");
    };
    assert!(program.functions[0].parameters.is_empty());
    let Type::Record(element) = program.functions[1].result else {
        panic!("expected private Element");
    };
    assert_eq!(program.functions[1].parameters, [Type::Str]);
    for record in [storage, element] {
        let [field] = program.records[record.0].fields.as_slice() else {
            panic!("expected one handle field");
        };
        assert_eq!((field.name.as_str(), field.ty), ("raw", COUNT));
    }

    // Test adapters expose only u32 values. The underlying app functions,
    // their selected source dependencies and imports remain as lowered.
    let storage_fn = c::FunctionId(program.functions.len());
    program.functions.push(Function {
        parameters: vec![],
        result: COUNT,
        blocks: vec![
            Block {
                parameters: vec![],
                instructions: vec![inst(
                    0,
                    Operation::Call {
                        function: c::FunctionId(0),
                        arguments: vec![],
                    },
                )],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(0),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(ValueId(1), Type::Record(storage))],
                instructions: vec![inst(
                    2,
                    Operation::RecordField {
                        record: ValueId(1),
                        field: 0,
                    },
                )],
                terminator: Terminator::Return(ValueId(2)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(
                    3,
                    Operation::Literal(Value::UInt {
                        ty: c::UInt::U32,
                        value: 0,
                    }),
                )],
                terminator: Terminator::Return(ValueId(3)),
            },
        ],
    });
    let required_fn = c::FunctionId(program.functions.len());
    program.functions.push(Function {
        parameters: vec![],
        result: COUNT,
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                inst(0, Operation::Literal(Value::Str(SELECTOR.into()))),
                inst(
                    1,
                    Operation::Call {
                        function: c::FunctionId(1),
                        arguments: vec![ValueId(0)],
                    },
                ),
                inst(
                    2,
                    Operation::RecordField {
                        record: ValueId(1),
                        field: 0,
                    },
                ),
            ],
            terminator: Terminator::Return(ValueId(2)),
        }],
    });
    let unit = c::CompilationUnit::validate_with_hosts(
        program.functions,
        [("storageRaw", storage_fn), ("requiredRaw", required_fn)]
            .into_iter()
            .map(|(name, function)| Export {
                name: name.into(),
                function,
            })
            .collect(),
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
        program.enums,
        capabilities,
    )
    .unwrap();
    (unit, targets)
}

fn data_url(source: &str) -> String {
    let mut url = "data:text/javascript,".to_owned();
    for byte in source.bytes() {
        write!(&mut url, "%{byte:02X}").unwrap();
    }
    url
}

#[test]
#[ignore = "requires the unchanged revised TodoMVC Charon input and generated Lean host table"]
fn revised_todo_result_leaf_targets() {
    let source: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");

    // Test-only host imports. The generated module still decodes the original
    // typed host signatures before calling the unchanged leaf helpers.
    let host = data_url(
        r#"
        export function dom_local_storage() {
            trace.push(['storage']); return incoming();
        }
        export function dom_query(parent, selector) {
            trace.push(['query', parent, selector]); return incoming();
        }
    "#,
    );
    let generate = |document: &Json| {
        let (unit, targets) = close(lower(document, &bindings).unwrap());
        assert!(targets.wire_imports.is_empty() && targets.wire_fields.is_empty());
        assert_eq!(targets.imports.len(), 2);
        let imports = targets
            .imports
            .iter()
            .map(|target| {
                assert_eq!(target.specifier, "./dom-checked.mjs");
                assert!(matches!(
                    target.exported_name.as_str(),
                    "dom_local_storage" | "dom_query"
                ));
                backend_js::HostImport {
                    capability: target.capability,
                    specifier: &host,
                    exported_name: &target.exported_name,
                }
            })
            .collect::<Vec<_>>();
        let module = backend_js::lower_unit_with_host_imports(&unit, &imports).unwrap();
        (module, crate::declarations::emit(&unit).unwrap())
    };
    let (first, declarations) = generate(&source);
    let (repeat, repeat_declarations) = generate(&source);
    assert_eq!(first.source(), repeat.source());
    assert_eq!(declarations, repeat_declarations);

    let script = r#"
        import assert from 'node:assert/strict';
        globalThis.trace = [];
        const {storageRaw, requiredRaw} = await import(process.argv[1]);
        const selector = process.argv[2];
        const modes = [
            [storageRaw, ['storage'], 0],
            [requiredRaw, ['query', 0, selector], undefined],
        ];
        for (const [invoke, path, absent] of modes) {
            const trap = {name: 'Error', message: 'Rust panic'};
            for (const raw of [1, 372, 0xffffffff]) {
                globalThis.incoming = () => ({
                    get ok() { trace.push(['ok']); return raw; },
                });
                assert.equal(invoke(), raw);
                assert.deepEqual(trace.splice(0), [path, ['ok']]);
            }
            incoming = () => ({ok: 0});
            if (absent === undefined) assert.throws(invoke, trap);
            else assert.equal(invoke(), absent);
            assert.deepEqual(trace.splice(0), [path]);
            incoming = () => ({get err() {
                trace.push(['err']);
                return {get name() { trace.push(['name']); return 'SecurityError'; }};
            }});
            if (absent === undefined) assert.throws(invoke, trap);
            else assert.equal(invoke(), absent);
            assert.deepEqual(trace.splice(0), [path, ['err'], ['name']]);
            for (const malformed of [{ok: -1}, {ok: 2 ** 32}, {ok: 1, err: {}}, {err: {name: 1}}]) {
                incoming = () => malformed;
                assert.throws(invoke, {name: 'TypeError', message: 'Invalid Rust value'});
                assert.deepEqual(trace.splice(0), [path]);
            }
            const original = {message: 'original host exception'};
            incoming = () => {throw original;};
            assert.throws(invoke, error => error === original);
            assert.deepEqual(trace.splice(0), [path]);
            incoming = () => ({get ok() {trace.push(['ok']); throw original;}});
            assert.throws(invoke, error => error === original);
            assert.deepEqual(trace.splice(0), [path, ['ok']]);
        }
    "#;
    let output = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .args([data_url(first.source()), SELECTOR.into()])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "{}",
        stderr
            .lines()
            .take(24)
            .filter(|line| !line.contains("data:text/javascript,"))
            .collect::<Vec<_>>()
            .join("\n")
    );

    let mut forged_copy = source.clone();
    let steps = function_body(&mut forged_copy, &["js_dom", "local_storage"]);
    let branch = &mut steps
        .iter_mut()
        .find_map(|step| step["kind"].get_mut("Switch"))
        .unwrap()["branches"][0]["statements"]
        .as_array_mut()
        .unwrap();
    let copy_witness = branch
        .iter()
        .find_map(|step| step.pointer("/kind/Assign/1/Use/0/Copy/1").cloned())
        .unwrap();
    let payload = branch
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Assign/1/Aggregate/1/0"))
        .unwrap();
    *payload = json!({"Copy":[payload["Move"].clone(), copy_witness]});
    assert_eq!(
        lower(&forged_copy, &bindings).err().unwrap(),
        "Result construction requires an owned local Option record move",
    );

    let mut altered_cleanup = source.clone();
    let steps = function_body(&mut altered_cleanup, &["todomvc", "view", "found"]);
    let failure = steps
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Switch/branches/1/statements"))
        .unwrap()
        .as_array_mut()
        .unwrap();
    let unwind = failure
        .iter_mut()
        .find_map(|step| step.pointer_mut("/kind/Panic/on_unwind/statements"))
        .unwrap();
    unwind[1]["kind"] = json!({"StorageLive":1});
    assert_eq!(
        lower(&altered_cleanup, &bindings).err().unwrap(),
        "literal panic refuses observable or unclassified unwind effects",
    );

    let mut changed = source;
    let searcher = changed["translated"]["type_decls"].as_array_mut().unwrap().iter_mut().find(|decl| {
        decl["item_meta"]["name"] == json!([{"Ident":["core",0]},{"Ident":["str",0]},{"Ident":["pattern",0]},{"Ident":["StrSearcher",0]}])
    }).unwrap();
    searcher["generics"]["regions"][0]["variance"] = json!("Invariant");
    assert_eq!(
        lower(&changed, &bindings).err().unwrap(),
        "alias or opaque nominal trait argument requires separate admission",
    );
}
