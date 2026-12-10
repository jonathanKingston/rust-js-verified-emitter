use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn run(source: &str, checks: &str) {
    let script = format!(
        "let source='';for await(const chunk of process.stdin)source+=chunk;const m=await import('data:text/javascript,'+encodeURIComponent(source));const assert=(await import('node:assert/strict')).default;{checks}"
    );
    let mut child = Command::new("node")
        .args(["--input-type=module", "--eval", &script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
#[test]
fn strict_null_is_distinct_from_unit_undefined_and_coercive_objects() {
    let mut b = ModuleBuilder::new();
    let test = b.symbol("test").unwrap();
    let value = b.symbol("value").unwrap();
    let null = b.symbol("null_value").unwrap();
    let unit = b.symbol("unit_value").unwrap();
    let module = b
        .finish(
            vec![
                Stmt::constant(&null, Expr::null()),
                Stmt::constant(&unit, Expr::unit()),
                Stmt::function(
                    &test,
                    vec![value.clone()],
                    vec![Stmt::return_(Expr::is_null(&value))],
                ),
            ],
            vec![
                ("test".into(), test),
                ("nullValue".into(), null),
                ("unitValue".into(), unit),
            ],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    run(
        module.source(),
        "assert.equal(m.nullValue,null);assert.equal(m.unitValue,undefined);assert.equal(m.test(null),true);for(const x of [undefined,0,false,'',NaN,{}])assert.equal(m.test(x),false);let coerced=0;assert.equal(m.test({valueOf(){coerced++;return null},toString(){coerced++;return 'null'}}),false);assert.equal(coerced,0);",
    );
}
#[test]
fn schema_reads_preserve_getter_order_exact_counts_and_error_identity() {
    let mut b = ModuleBuilder::new();
    let f = b.symbol("observe").unwrap();
    let object = b.symbol("object").unwrap();
    let first = b.admit_schema_field("first");
    let second = b.admit_schema_field("second");
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![object.clone()],
                vec![Stmt::return_(Expr::record(vec![
                    Expr::schema_field_read(&object, &first),
                    Expr::schema_field_read(&object, &second),
                    Expr::schema_field_read(&object, &first),
                ]))],
            )],
            vec![("observe".into(), f)],
        )
        .unwrap();
    run(
        module.source(),
        r#"let reads=[];const object={get first(){reads.push('first');return reads.length},get second(){reads.push('second');return 2}};assert.deepEqual(m.observe(object),[1,2,3]);assert.deepEqual(reads,['first','second','first']);for(const error of[new TypeError('stop'),new RangeError('stop')]){reads=[];assert.throws(()=>m.observe({get first(){reads.push('first');throw error},get second(){reads.push('second');return 1}}),e=>e===error);assert.deepEqual(reads,['first']);}let keys=[];assert.deepEqual(m.observe(new Proxy({first:1,second:2},{get(target,key){keys.push(key);return target[key]}})),[1,2,1]);assert.deepEqual(keys,['first','second','first']);assert.throws(()=>m.observe(null),TypeError);assert.throws(()=>m.observe(undefined),TypeError);"#,
    );
}
#[test]
fn schema_labels_are_literal_data_and_keep_ordinary_property_semantics() {
    let labels = [
        "value",
        "__proto__",
        "constructor",
        "with space",
        "quote\"\\\n\0🦀\u{2028}",
        r#"x"]; globalThis.injected = true; //"#,
    ];
    let mut b = ModuleBuilder::new();
    let f = b.symbol("observe").unwrap();
    let object = b.symbol("object").unwrap();
    let fields = labels
        .iter()
        .map(|name| b.admit_schema_field(*name))
        .collect::<Vec<_>>();
    let values = fields
        .iter()
        .map(|field| Expr::schema_field_read(&object, field))
        .collect();
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![object],
                vec![Stmt::return_(Expr::record(values))],
            )],
            vec![("observe".into(), f)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    run(
        module.source(),
        r#"const keys=["value","__proto__","constructor","with space","quote\"\\\n\u0000🦀\u2028","x\"]; globalThis.injected = true; //"];let trace=[];const prototype={};for(const[key,i]of keys.map((key,i)=>[key,i]))Object.defineProperty(prototype,key,{get(){trace.push(key);return i}});const object=Object.create(prototype);assert.deepEqual(m.observe(object),keys.map((_,i)=>i));assert.deepEqual(trace,keys);assert.equal(globalThis.injected,undefined);"#,
    );
}

#[test]
fn child_capture_keeps_identity_after_parent_replacement() {
    let mut b = ModuleBuilder::new();
    let f = b.symbol("capture").unwrap();
    let parent = b.symbol("parent").unwrap();
    let mutate = b.symbol("mutate").unwrap();
    let child = b.symbol("child").unwrap();
    let child_key = b.admit_schema_field("child");
    let value_key = b.admit_schema_field("value");
    let module = b
        .finish(
            vec![Stmt::function(
                &f,
                vec![parent.clone(), mutate.clone()],
                vec![
                    Stmt::constant(&child, Expr::schema_field_read(&parent, &child_key)),
                    Stmt::expression(Expr::call(Expr::local(&mutate), vec![])),
                    Stmt::return_(Expr::record(vec![
                        Expr::local(&child),
                        Expr::schema_field_read(&child, &value_key),
                        Expr::schema_field_read(&parent, &child_key),
                    ])),
                ],
            )],
            vec![("capture".into(), f)],
        )
        .unwrap();
    run(
        module.source(),
        "const old={value:1},next={value:2};let current=old,reads=0;const parent={get child(){reads++;return current}};const result=m.capture(parent,()=>{current=next});assert.equal(result[0],old);assert.equal(result[1],1);assert.equal(result[2],next);assert.equal(reads,2);",
    );
}
#[test]
fn field_and_receiver_ownership_and_receiver_scope_are_checked() {
    for mode in 0..3 {
        let mut b = ModuleBuilder::new();
        let mut other = ModuleBuilder::new();
        let object = b.symbol("object").unwrap();
        let foreign_object = other.symbol("object").unwrap();
        let f = b.symbol("f").unwrap();
        let field = if mode == 0 {
            other.admit_schema_field("value")
        } else {
            b.admit_schema_field("value")
        };
        let receiver = if mode == 1 { &foreign_object } else { &object };
        let parameters = if mode == 2 {
            vec![]
        } else {
            vec![object.clone()]
        };
        let error = b
            .finish(
                vec![Stmt::function(
                    &f,
                    parameters,
                    vec![Stmt::return_(Expr::schema_field_read(receiver, &field))],
                )],
                vec![("f".into(), f)],
            )
            .unwrap_err();
        match mode {
            0 => assert_eq!(error, BuildError::ForeignSchemaField),
            1 => assert_eq!(error, BuildError::ForeignSymbol),
            _ => assert!(matches!(error, BuildError::OutOfScope(_))),
        }
    }
}
