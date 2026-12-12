//! Isolated Core adapters expose only the checked route for these controls.
use super::*;
use crate::llbc_unit::revised_todo_leaves_fixture::{data_url, function_body, read};
use serde_json::{Value as Json, json};

fn check_route(document: Json, bindings: &[u8]) -> Result<Update> {
    let source: l::Source = serde_json::from_value(document).unwrap();
    let profile = source.translated.pointer_width()?;
    let hosts = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let records = source_records(&source, profile, &hosts, true)?;
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("route"))
        .unwrap();
    let model = &root.signature["inputs"][0]["Untagged"]["Ref"][1];
    crate::scalar_core::owned_text::projected_mut::hash_change::checked::check(
        &source,
        root.def_id,
        model,
        &records,
    )
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC and DOM bindings"]
fn revised_todo_route_refusals() {
    let original: Json = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let b = read("LLBC_REVISED_TODO_HOSTS");
    let route = &["todomvc", "route"][..];
    let ok = "/Switch/branches/0/statements/";
    for (path, i, key, v) in [
        (
            route,
            3,
            "/Call/on_unwind/statements/0/kind/StorageDead",
            json!(2),
        ),
        (route, 4, "/Switch/data/branches/0/1", json!(1)),
        (
            route,
            4,
            "/ok/1/kind/Assign/1/Use/0/Move/kind/Projection/1/Field/0",
            json!(1),
        ),
        (
            route,
            4,
            "/ok/5/kind/Call/call/args/0/Move/kind/Local",
            json!(4),
        ),
        (
            route,
            4,
            "/ok/10/kind/Assign/1/Ref/ptr_metadata/Read/kind/Projection/0/kind/Local",
            json!(10),
        ),
        (
            route,
            4,
            "/ok/13/kind/Assign/1/Ref/ptr_metadata/Const/Untagged/kind/Integer/Unsigned/1",
            json!("9"),
        ),
        (
            route,
            4,
            "/ok/15/kind/Call/call/args/0/Move/kind/Local",
            json!(9),
        ),
        (
            route,
            4,
            "/ok/16/kind/Switch/branches/1/statements/10/kind/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(3),
        ),
        (
            route,
            4,
            "/ok/16/kind/Switch/branches/0/statements/0/kind/StorageDead",
            json!(8),
        ),
        (
            route,
            4,
            "/ok/19/kind/Drop/on_unwind/statements/0/kind/Drop/fn_ptr/kind/Fun",
            json!(999999),
        ),
        (
            route,
            4,
            "/Switch/branches/1/statements/0/kind/Assign/1/Aggregate/0/Adt/1",
            json!(31),
        ),
        (route, 6, "/Drop/kind", json!("Precise")),
        (route, 10, "/Assign/1/Ref/kind", json!("Shared")),
        (route, 13, "/Call/call/args/1/Move/kind/Local", json!(2)),
        (
            &["todomvc", "todo", "set_filter"],
            3,
            "/Assign/0/kind/Projection/1/Field/1",
            json!(1),
        ),
        (
            &["js_dom", "hash"],
            1,
            "/Call/call/func/Regular/kind/Fun",
            json!(999999),
        ),
        (
            &["js_dom", "text_eq"],
            5,
            "/Call/call/args/0/Move/kind/Local",
            json!(4),
        ),
    ] {
        let mut changed = original.clone();
        let at = function_body(&mut changed, path)[i]["kind"]
            .pointer_mut(&key.replace("/ok/", ok))
            .unwrap();
        assert_ne!(*at, v);
        *at = v;
        assert!(
            check_route(changed, &b).is_err(),
            "accepted {path:?} {i} {key}"
        );
    }
    // A different legitimate Err constructor must not be collapsed into the default.
    let mut changed = original;
    function_body(&mut changed, route)[4]["kind"]["Switch"]["branches"][1]["statements"][0]["kind"]
        ["Assign"][1]["Aggregate"][0]["Adt"][1] = json!(2);
    let other = check_route(changed, &b).unwrap();
    assert_eq!((other.route.values, other.error), ([1, 2, 0], 2));
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC and DOM bindings"]
fn revised_todo_route_execution() {
    let data = read("LLBC_REVISED_TODO");
    let b = read("LLBC_REVISED_TODO_HOSTS");
    let plan = check_route(serde_json::from_slice(&data).unwrap(), &b).unwrap();
    assert_eq!(plan.route.labels, ["#/active", "#/completed"]);
    assert_eq!((plan.route.values, plan.error), ([1, 2, 0], 0));
    let source: l::Source = serde_json::from_slice(&data).unwrap();
    let hosts = crate::llbc_host_capabilities::resolve(&source, &b).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let new_model = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("new_model"))
        .unwrap()
        .def_id;
    let mut unit = lower_configured(
        &source,
        &[],
        profile,
        &hosts,
        true,
        None,
        PrivateDependencies {
            callees: &[new_model],
            hosts: &plan.hosts(),
        },
    )
    .unwrap();
    let make = unit.calls[&new_model].function;
    let Type::Record(model) = unit.functions[make.0].result else {
        panic!()
    };
    unit.targets.external = Some(c::ExternalAbi {
        roots: vec![],
        capabilities: vec![],
    });
    let (owned, live) = append(&plan, model, true, &mut unit).unwrap();
    let root = live.unwrap().function;
    let initial = c::FunctionId(unit.functions.len());
    unit.functions.push(c::Function {
        parameters: vec![],
        result: Type::Record(model),
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![
                call(0, make, &[]),
                instruction(
                    1,
                    Op::RecordAllocate {
                        value: ValueId(0),
                        access: RW,
                    },
                ),
                call(2, owned.function, &[1]),
                instruction(3, Op::RecordSnapshot(ValueId(1))),
            ],
            terminator: End::Return(ValueId(3)),
        }],
    });
    let (program, caps, targets) = unit.into_artifacts();
    let mut abi = targets.external.unwrap();
    abi.roots.push(root);
    let effects = abi.capabilities.iter().map(|c| c.id).collect::<Vec<_>>();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        program.functions,
        vec![
            c::Export {
                name: "live".into(),
                function: root,
            },
            c::Export {
                name: "initial".into(),
                function: initial,
            },
        ],
        profile,
        program.records,
        program.enums,
        caps,
        abi,
    )
    .unwrap();
    let host = data_url(
        "export function dom_hash(){return globalThis.readHash()} export function dom_text_eq(a,b){return globalThis.compare(a,b)}",
    );
    let imports = targets
        .imports
        .iter()
        .map(|t| backend_js::HostImport {
            capability: t.capability,
            specifier: &host,
            exported_name: &t.exported_name,
        })
        .collect::<Vec<_>>();
    let generate = || {
        backend_js::lower_unit_with_external_targets(
            &unit,
            &imports,
            &[],
            None,
            backend_js::CheckedExternalTargets {
                roots: &[root],
                effects: &effects,
            },
        )
        .unwrap()
    };
    let js = generate();
    assert_eq!(js.source(), generate().source());
    let script = r##"
        import assert from "node:assert/strict";
        const {live,initial}=await import(process.argv[1]);
        for(const [input,expected,calls] of [
            [{ok:"#/active"},1,1],[{ok:"#/completed"},2,2],[{ok:"🌙"},0,2],[{err:{name:"SecurityError"}},0,0],
            ["hash",null,0], ["first",null,1], ["second",null,2], ["setter",1,1]
        ]) for(const owned of [true,false]){
            const failure=new Error("host");
            const trace=[];
            const tasks=[];
            let current=2;
            const model={tasks,next_id:7,get filter(){return current},set filter(x){
                trace.push(x);
                if(input==="setter")throw failure;
                current=x;
            }};
            globalThis.readHash=()=>{
                trace.push("hash");
                if(input==="hash")throw failure;
                return typeof input==="string"?{ok:input==="setter"?"#/active":"!"}:input;
            };
            globalThis.compare=(s,label)=>{
                trace.push(label);
                if((input==="first" && trace.length===2)||(input==="second" && trace.length===3))throw failure;
                return s===label;
            };
            const run=()=>owned?initial():live(model);
            const failed=expected===null||(!owned && input==="setter");
            if(failed) assert.throws(run,e=>e===failure);
            else if(owned) assert.deepEqual(run(),{tasks:[],next_id:1,filter:expected});
            else run();
            assert.deepEqual(trace,["hash",...["#/active","#/completed"].slice(0,calls),...(!owned && expected!==null?[expected]:[])]);
            assert.equal(model.filter,owned||failed?2:expected);
            assert.equal(model.tasks,tasks);
            assert.equal(model.next_id,7);
        }
    "##;
    let output = std::process::Command::new("node")
        .args(["--input-type=module", "-e", script, &data_url(js.source())])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| !line.contains("data:text/javascript,"))
            .take(16)
            .collect::<Vec<_>>()
            .join("\n")
    );
}
