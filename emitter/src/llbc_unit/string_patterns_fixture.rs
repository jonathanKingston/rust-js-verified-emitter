//! Tests use the unchanged revised extraction, never a handwritten call facsimile.
use super::revised_todo_leaves_fixture::{function_body, read};
use super::*;
use serde_json::{Value, json};
use std::io::Write;
use std::process::{Command, Stdio};

fn lower(source: &l::Source, name: &str) -> Result<Program> {
    let hosts = crate::llbc_host_capabilities::resolve(source, &read("LLBC_REVISED_TODO_HOSTS"))?;
    let (program, capabilities, _) = lower_hosted(
        source,
        &[name.to_owned()],
        source.translated.pointer_width()?,
        &hosts,
        true,
    )?;
    assert!(capabilities.is_empty());
    Ok(program)
}

fn checked(source: &l::Source, name: &str) -> c::CompilationUnit {
    let p = lower(source, name).unwrap();
    c::CompilationUnit::validate_with_hosts(
        p.functions,
        vec![c::Export {
            name: "run".into(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustText,
        source.translated.pointer_width().unwrap(),
        p.records,
        p.enums,
        vec![],
    )
    .unwrap()
}

fn node(unit: &c::CompilationUnit, cases: Vec<Value>) {
    let generate = || backend_js::lower_unit(unit).unwrap();
    let emitted = generate();
    assert_eq!(emitted.source(), generate().source());
    let code = format!(
        r#"import assert from "node:assert/strict";
        const {{run}}=await import("data:text/javascript,"+encodeURIComponent({}));
        for(const [input,expected] of {})assert.deepEqual(run(input),expected);
        for(const invalid of [null,0,{{}},new String("x"),"\ud800","\udfff"])assert.throws(()=>run(invalid));"#,
        json!(emitted.source()),
        json!(cases)
    );
    let mut child = Command::new("node")
        .arg("--input-type=module")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(code.as_bytes())
        .unwrap();
    assert!(child.wait().unwrap().success());
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn suffix_loop_and_prefix_search() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    assert_eq!(
        owned_text::Intrinsics::identify(&source)
            .unwrap()
            .patterns
            .values()
            .filter(|r| r.is_ok())
            .count(),
        6
    );
    let unit = checked(&source, "escapes_next");
    let mut cases = vec![];
    for input in ["", "a", "\\\"", "💡\\🚀", "é\u{301}", "\0\n", "\\"] {
        for i in 0..9 {
            let input = input.to_owned() + &"\\".repeat(i);
            let expected = input.chars().rev().take_while(|c| *c == '\\').count() % 2 != 0;
            assert_eq!(
                unit.execute(
                    c::FunctionId(0),
                    &[c::Value::Str(input.as_str().into())],
                    10000
                )
                .unwrap(),
                c::Value::Bool(expected)
            );
            cases.push(json!([input, expected]));
        }
    }
    node(&unit, cases);
    let p = lower(&source, "leading_digit").unwrap();
    assert!(
        p.functions[0]
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|i| matches!(i.operation, c::Operation::StrStripPrefix { .. }))
    );
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn suffix_refuses_changed_source() {
    let mut original: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let path = &["todomvc", "json", "escapes_next"];
    let mut check = |edit: fn(&mut Value)| {
        let body = function_body(&mut original, path);
        let backup = body.clone();
        edit(&mut body[7]["kind"]["Loop"]["statements"]);
        let source: l::Source = serde_json::from_value(original.clone()).unwrap();
        assert!(lower(&source, "escapes_next").is_err());
        *function_body(&mut original, path) = backup;
    };
    check(|b| b[5]["kind"]["Call"]["call"]["safety"] = json!("Unsafe"));
    check(|b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"][0]["skip_binder"]
            ["Untagged"]["kind"]["TraitImpl"]["id"] = json!(0)
    });
    check(|b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"][1]["skip_binder"]
            ["Untagged"]["kind"]["TraitImpl"]["generics"]["regions"][0]["Body"] = json!(99999)
    });
    check(|b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]["kind"]["TraitImpl"]["id"] =
            json!(0)
    });
    check(|b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][0] =
            json!(0)
    });
    check(|b| {
        b[7]["kind"]["Switch"]["branches"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1)
    });
    check(|b| b[5]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"] = json!("Return"));
}
