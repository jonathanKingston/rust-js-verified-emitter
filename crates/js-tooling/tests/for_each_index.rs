//! Controlled-loop syntax/scope evidence; source array shape is a caller fact.
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};
use std::{
    io::Write,
    process::{Command, Stdio},
};
fn n(value: u64) -> Expr {
    Expr::number(value).unwrap()
}
#[test]
fn controlled_indices_copy_owned_array_in_order_and_continue_updates_counter() {
    let mut m = ModuleBuilder::new();
    let run = m.symbol("run").unwrap();
    let input = m.symbol("array").unwrap();
    let output = m.symbol("array").unwrap();
    let index = m.numeric_index("index").unwrap();
    let generated = m
        .finish(
            vec![Stmt::function(
                &run,
                vec![],
                vec![
                    Stmt::constant(&input, Expr::record(vec![n(10), n(20), n(30)])),
                    Stmt::constant(&output, Expr::record(vec![])),
                    Stmt::for_each_index(
                        &input,
                        &index,
                        vec![
                            Stmt::indexed_write(
                                &output,
                                &index,
                                Expr::indexed_read(&input, &index),
                            ),
                            Stmt::continue_(),
                        ],
                    ),
                    Stmt::return_(Expr::local(&output)),
                ],
            )],
            vec![("run".into(), run)],
        )
        .unwrap();
    assert!(generated.scopes().unresolved.is_empty());
    assert!(generated.source().contains("for (let "));
    let script = "import assert from'node:assert/strict';let s='';for await(const c of process.stdin)s+=c;const m=await import('data:text/javascript,'+encodeURIComponent(s));assert.deepEqual(m.run(),[10,20,30]);assert.notEqual(m.run(),m.run());console.log('CONTROLLED ARRAY LOOP PASS');";
    let mut child = Command::new("node")
        .args(["--input-type=module", "-e", script])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(generated.source().as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"CONTROLLED ARRAY LOOP PASS\n");
    assert!(result.stderr.is_empty());
}
#[test]
fn controlled_tokens_are_owned_once_and_cannot_escape_loop_scope() {
    for mode in ["escape", "duplicate", "foreign-index", "foreign-array"] {
        let mut m = ModuleBuilder::new();
        let array = m.symbol("array").unwrap();
        let index = m.numeric_index("index").unwrap();
        let mut other = ModuleBuilder::new();
        let foreign_index = other.numeric_index("index").unwrap();
        let foreign_array = other.symbol("array").unwrap();
        let mut body = vec![Stmt::constant(&array, Expr::record(vec![]))];
        body.push(Stmt::for_each_index(
            if mode == "foreign-array" {
                &foreign_array
            } else {
                &array
            },
            if mode == "foreign-index" {
                &foreign_index
            } else {
                &index
            },
            vec![],
        ));
        match mode {
            "escape" => body.push(Stmt::expression(Expr::index_value(&index))),
            "duplicate" => body.push(Stmt::for_each_index(&array, &index, vec![])),
            _ => {}
        }
        let error = m.finish(body, vec![]).unwrap_err();
        match mode {
            "escape" => assert!(matches!(error, BuildError::OutOfScope(_))),
            "duplicate" => assert!(matches!(error, BuildError::DuplicateBinding(_))),
            _ => assert_eq!(error, BuildError::ForeignSymbol),
        }
    }
}
