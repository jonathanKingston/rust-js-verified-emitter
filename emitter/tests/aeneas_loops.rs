//! Synthetic functional interchange tests. Fresh Rust/Aeneas extraction and
//! source proof production are separate from this IR-to-Core/backend contract.
use core_ir::{CompilationUnit, ExecutionError, FunctionId, Trap, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
use std::{
    fs,
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
fn num(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn compile(parameters: Json, result: Json, body: Json) -> Result<CompilationUnit, String> {
    let doc = json!({"version":1,"functions":[{"name":"fixture","parameters":parameters,"result":result,"body":body}]});
    compile_document(doc)
}
fn compile_document(doc: Json) -> Result<CompilationUnit, String> {
    compilation::compile("aeneas", &serde_json::to_vec(&doc).unwrap(), &serde_json::to_vec(&json!({"roots":["fixture"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"})).unwrap())
}
fn rotate() -> Json {
    json!([
        "loop",
        "u32",
        ["u32", "u32", "u32"],
        [["param", 0], ["param", 1], ["param", 2]],
        [
            "branch",
            ["greater", ["local", 0], ["literal", 0]],
            [
                "bind",
                "u32",
                ["sub", ["local", 0], ["literal", 1]],
                ["continue", [["local", 3], ["local", 2], ["local", 1]]]
            ],
            ["done", ["local", 1]]
        ]
    ])
}
struct ModuleDir(std::path::PathBuf);
impl Drop for ModuleDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn node(unit: &CompilationUnit, assertions: &str) {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let directory = ModuleDir(std::env::temp_dir().join(format!(
        "aeneas-loop-ir-{}-{stamp}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )));
    fs::create_dir(&directory.0).unwrap();
    let path = directory.0.join("module.mjs");
    fs::write(&path, backend_js::lower_unit(unit).unwrap().source()).unwrap();
    let script = format!(
        "import assert from 'node:assert/strict';import {{pathToFileURL}} from 'node:url';const m=await import(pathToFileURL(process.argv[1]));{assertions}"
    );
    let result = Command::new("node")
        .args(["--input-type=module", "-e", &script])
        .arg(&path)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
#[test]
fn simultaneous_updates_keep_original_captures_and_do_not_grow_the_js_stack() {
    let unit = compile(json!(["u32", "u32", "u32"]), json!("u32"), rotate()).unwrap();
    for n in [0, 1, 2, 3, 16] {
        assert_eq!(
            unit.execute(FunctionId(0), &[num(n), num(7), num(9)], 10000),
            Ok(num(if n % 2 == 0 { 7 } else { 9 }))
        );
    }
    node(
        &unit,
        "assert.equal(m.run(100000,7,9),7);assert.equal(m.run(100001,7,9),9);assert(Object.is(m.run(0,-0,9),-0));assert(Object.is(m.run(1,9,-0),-0));let touched=0;assert.throws(()=>m.run({valueOf(){touched++;return 1}},7,9),RangeError);assert.equal(touched,0);",
    );
    let captured = compile(
        json!(["u32", "u32", "u32"]),
        json!("u32"),
        json!(["bind", "u32", rotate(), ["add", ["local", 0], ["param", 1]]]),
    )
    .unwrap();
    assert_eq!(
        captured.execute(FunctionId(0), &[num(1), num(7), num(9)], 10000),
        Ok(num(16))
    );
    node(
        &captured,
        "assert.equal(m.run(1,7,9),16);assert.equal(m.run(2,7,9),14);",
    );
}
#[test]
fn nested_loops_transfer_results_to_the_correct_outer_frame() {
    let inner = json!([
        "loop",
        "u32",
        ["u32", "u32"],
        [["literal", 2], ["local", 1]],
        [
            "branch",
            ["greater", ["local", 3], ["literal", 0]],
            [
                "bind",
                "u32",
                ["add", ["local", 4], ["literal", 1]],
                [
                    "bind",
                    "u32",
                    ["sub", ["local", 3], ["literal", 1]],
                    ["continue", [["local", 6], ["local", 5]]]
                ]
            ],
            ["done", ["local", 4]]
        ]
    ]);
    let outer = json!([
        "loop",
        "u32",
        ["u32", "u32"],
        [["param", 0], ["literal", 0]],
        [
            "branch",
            ["greater", ["local", 0], ["literal", 0]],
            [
                "bind",
                "u32",
                ["sub", ["local", 0], ["literal", 1]],
                [
                    "bind",
                    "u32",
                    inner,
                    ["continue", [["local", 2], ["local", 3]]]
                ]
            ],
            ["done", ["local", 1]]
        ]
    ]);
    let unit = compile(json!(["u32"]), json!("u32"), outer).unwrap();
    for n in [0, 1, 3, 16] {
        assert_eq!(
            unit.execute(FunctionId(0), &[num(n)], 10000),
            Ok(num(n * 2))
        );
    }
    node(
        &unit,
        "for(const n of [0,1,3,16])assert.equal(m.run(n),n*2);",
    );
}
#[test]
fn private_calls_and_unused_checked_effects_are_kept_inside_iteration() {
    let body = json!([
        "loop",
        "u32",
        ["u32", "u32"],
        [["param", 0], ["param", 1]],
        [
            "branch",
            ["greater", ["local", 0], ["literal", 0]],
            [
                "bind",
                "u32",
                ["call", "advance", [["local", 1]]],
                [
                    "bind",
                    "u32",
                    ["sub", ["local", 0], ["literal", 1]],
                    ["continue", [["local", 3], ["local", 2]]]
                ]
            ],
            ["done", ["local", 1]]
        ]
    ]);
    let unit=compile_document(json!({"version":1,"functions":[
      {"name":"fixture","parameters":["u32","u32"],"result":"u32","body":body},
      {"name":"advance","parameters":["u32"],"result":"u32","body":["add",["param",0],["literal",1]]}]})).unwrap();
    assert_eq!(unit.functions().len(), 2);
    assert_eq!(
        unit.execute(FunctionId(0), &[num(3), num(7)], 10000),
        Ok(num(10))
    );
    assert_eq!(
        unit.execute(FunctionId(0), &[num(1), num(u32::MAX)], 10000),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    node(
        &unit,
        "assert.equal(m.run(3,7),10);assert.throws(()=>m.run(1,4294967295),{name:'Error',message:'Rust panic'});",
    );
    let unused = json!([
        "loop",
        "unit",
        ["u32"],
        [["param", 0]],
        [
            "branch",
            ["greater", ["local", 0], ["literal", 0]],
            [
                "bind",
                "u32",
                ["add", ["param", 1], ["literal", 1]],
                [
                    "bind",
                    "u32",
                    ["sub", ["local", 0], ["literal", 1]],
                    ["continue", [["local", 2]]]
                ]
            ],
            ["done", ["unit"]]
        ]
    ]);
    let unit = compile(json!(["u32", "u32"]), json!("unit"), unused).unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[num(0), num(u32::MAX)], 1000),
        Ok(Value::Unit)
    );
    assert_eq!(
        unit.execute(FunctionId(0), &[num(1), num(u32::MAX)], 1000),
        Err(ExecutionError::Trap(Trap::Overflow))
    );
    node(
        &unit,
        "assert.equal(m.run(0,4294967295),undefined);assert.throws(()=>m.run(1,4294967295),{name:'Error',message:'Rust panic'});",
    );
}
#[test]
fn malformed_loop_scopes_types_and_arities_are_refused() {
    for body in [
        json!(["continue", []]),
        json!(["done", ["literal", 1]]),
        json!(["loop", "u32", ["u32"], [], ["done", ["literal", 0]]]),
        json!([
            "loop",
            "u32",
            ["u32"],
            [["boolean", true]],
            ["done", ["literal", 0]]
        ]),
        json!(["loop", "u32", ["u32"], [["literal", 0]], ["continue", []]]),
        json!([
            "loop",
            "u32",
            ["u32"],
            [["literal", 0]],
            ["continue", [["boolean", true]]]
        ]),
        json!(["loop", "u32", [], [], ["done", ["boolean", true]]]),
        json!(["loop", "u32", [], [], ["ret", ["literal", 0]]]),
        json!([
            "loop",
            "u32",
            [],
            [],
            [
                "branch",
                ["boolean", true],
                ["done", ["literal", 0]],
                ["ret", ["literal", 0]]
            ]
        ]),
        json!(["loop",{"record":999},[],[],["continue",[]]]),
    ] {
        assert!(compile(json!([]), json!("u32"), body).is_err());
    }
    let forever = compile(
        json!([]),
        json!("u32"),
        json!(["loop", "u32", [], [], ["continue", []]]),
    )
    .unwrap();
    assert_eq!(
        forever.execute(FunctionId(0), &[], 25),
        Err(ExecutionError::StepLimit)
    );
    assert!(backend_js::lower_unit(&forever).is_ok());
}

#[test]
fn boolean_unit_and_record_loop_values_keep_their_types_and_snapshots() {
    let flag = compile(
        json!(["u32", "bool"]),
        json!("bool"),
        json!([
            "loop",
            "bool",
            ["u32", "bool"],
            [["param", 0], ["param", 1]],
            [
                "branch",
                ["greater", ["local", 0], ["literal", 0]],
                [
                    "bind",
                    "u32",
                    ["sub", ["local", 0], ["literal", 1]],
                    ["continue", [["local", 2], ["not", ["local", 1]]]]
                ],
                ["done", ["local", 1]]
            ]
        ]),
    )
    .unwrap();
    for n in 0..5 {
        assert_eq!(
            flag.execute(FunctionId(0), &[num(n), Value::Bool(false)], 1000),
            Ok(Value::Bool(n % 2 == 1))
        );
    }
    node(
        &flag,
        "assert.equal(m.run(3,false),true);assert.equal(m.run(2,true),true);",
    );
    let unit = compile(
        json!(["u32"]),
        json!("unit"),
        json!([
            "loop",
            "unit",
            ["u32", "unit"],
            [["param", 0], ["unit"]],
            [
                "branch",
                ["greater", ["local", 0], ["literal", 0]],
                [
                    "bind",
                    "u32",
                    ["sub", ["local", 0], ["literal", 1]],
                    ["continue", [["local", 2], ["local", 1]]]
                ],
                ["done", ["local", 1]]
            ]
        ]),
    )
    .unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[num(3)], 1000),
        Ok(Value::Unit)
    );
    node(&unit, "assert.equal(m.run(1000),undefined);");
    let next_record = json!([
        "record",
        0,
        [["local", 2], ["not", ["field", 0, 1, ["local", 1]]]]
    ]);
    let transfer = json!(["continue", [["local", 3], next_record]]);
    let decrement = json!([
        "bind",
        "u32",
        ["sub", ["local", 0], ["literal", 1]],
        transfer
    ]);
    let update = json!([
        "bind",
        "u32",
        ["add", ["field", 0, 0, ["local", 1]], ["literal", 1]],
        decrement
    ]);
    let initial = json!([
        ["param", 0],
        ["record", 0, [["param", 1], ["boolean", false]]]
    ]);
    let body = json!(["loop",{"record":0},["u32",{"record":0}],initial,
        ["branch",["greater",["local",0],["literal",0]],update,["done",["local",1]]]]);
    let record=compile_document(json!({"version":1,
      "records":[{"name":"State","fields":[{"name":"value","ty":"u32"},{"name":"enabled","ty":"bool"}]}],
      "functions":[{"name":"fixture","parameters":["u32","u32"],"result":{"record":0},"body":body}]})).unwrap();
    assert_eq!(
        record.execute(FunctionId(0), &[num(2), num(7)], 1000),
        Ok(Value::record(
            core_ir::RecordId(0),
            vec![num(9), Value::Bool(false)]
        ))
    );
    node(
        &record,
        "assert.deepEqual(m.run(2,7),{value:9,enabled:false});const a=m.run(1,7),b=m.run(1,7);a.value=99;assert.deepEqual(b,{value:8,enabled:true});assert.throws(()=>m.run(1,4294967295),{name:'Error',message:'Rust panic'});",
    );
}

#[test]
fn optional_record_loop_dispatch_preserves_nominal_payload_and_state_slots() {
    let mut doc = json!({
        "version": 1,
        "records": [{"name": "Source.Handle", "fields": [{"name": "raw", "ty": "u32"}]}],
        "functions": [{
            "name": "fixture", "parameters": ["bool", "u32"], "result": "u32",
            "body": ["bind", {"optional_record": 0},
                ["branch", ["param", 0],
                    ["ret", ["optional_record_some", 0, ["u32"], ["record", 0, [["param", 1]]]]],
                    ["ret", ["optional_record_none", 0]]],
                ["loop", "u32", [{"optional_record": 0}, "u32"], [["local", 0], ["literal", 17]],
                    ["match_optional_record", 0, ["u32"], ["local", 1],
                        ["continue", [["optional_record_none", 0], ["field", 0, 0, ["local", 3]]]],
                        ["done", ["local", 2]]]]
            ]
        }]
    });
    let unit = compile_document(doc.clone()).unwrap();
    for (present, raw, value) in [
        (false, u32::MAX, 17),
        (true, u32::MAX, u32::MAX),
        (true, 0, 0),
    ] {
        assert_eq!(
            unit.execute(FunctionId(0), &[Value::Bool(present), num(raw)], 500),
            Ok(num(value))
        );
    }
    node(
        &unit,
        "assert.equal(m.run(false,4294967295),17);assert.equal(m.run(true,4294967295),4294967295);assert.equal(m.run(true,0),0);",
    );
    doc["functions"][0]["body"][3][4][2] = json!(["bool"]);
    assert_eq!(
        compile_document(doc).unwrap_err(),
        "functional optional record layout mismatch"
    );
}
