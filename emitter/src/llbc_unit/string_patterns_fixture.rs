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

// Compile the actual private bodies unchanged, in an isolated test crate.
// A length frame keeps control bytes and missing values unambiguous.
fn native(inputs: &[String]) -> Vec<(String, Option<String>)> {
    use std::io::Read;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap();
    let dir = std::path::PathBuf::from(std::env::var_os("JSON_BUILD").unwrap());
    let binary = dir.join(format!("string-oracle-{}", std::process::id()));
    let code = format!(
        r#"#![allow(dead_code)]
#[path={:?}] mod todo;
mod original {{
{}
pub(super) fn run(){{
    use std::io::Write;
    fn emit(s:Option<String>){{
        let mut out=std::io::stdout().lock();
        out.write_all(&s.as_ref().map_or(u64::MAX,|s|s.len() as u64).to_le_bytes()).unwrap();
        if let Some(s)=s{{out.write_all(s.as_bytes()).unwrap()}}
    }}
    for input in {:?}{{
        emit(Some(encode_text(input)));
        emit(decode_escapes(input));
    }}
}}
}}
fn main(){{original::run()}}"#,
        root.join("src/todo.rs"),
        include_str!("../../../browser-rust/todomvc/src/json.rs"),
        inputs
    );
    let mut child = Command::new("rustc")
        .args(["--edition=2024", "-"])
        .arg("-o")
        .arg(&binary)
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
    let output = Command::new(binary).output().unwrap();
    assert!(output.status.success());
    let mut data = output.stdout.as_slice();
    let mut read = || {
        let mut n = [0; 8];
        data.read_exact(&mut n).unwrap();
        let n = u64::from_le_bytes(n);
        if n == u64::MAX {
            return None;
        }
        let mut buf = vec![0; usize::try_from(n).unwrap()];
        data.read_exact(&mut buf).unwrap();
        Some(String::from_utf8(buf).unwrap())
    };
    let values = inputs.iter().map(|_| (read().unwrap(), read())).collect();
    assert!(data.is_empty());
    values
}

#[test]
#[ignore = "requires saved revised LLBC and bindings and an isolated JSON_BUILD"]
fn escape_differential() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let encode = checked(&source, "encode_text");
    let decode = checked(&source, "decode_escapes");
    let mut inputs = vec![(0u8..32).map(char::from).collect::<String>() + "\\\"🚀"];
    inputs.extend(
        [
            "",
            "\\",
            "\\\\",
            "\\\\\\",
            "\\\"",
            "\"\\",
            "$&$$$1",
            "\\u0000",
            "\\u001f",
            "\\n",
            "\\u001F",
            "\\q",
            "\\uD83D\\uDE80",
            "💡e\u{301}",
            "🚀\\t🚁",
            "a\\b\\\\\\\"",
            "\\/",
            "\u{2028}\u{2029}",
        ]
        .map(str::to_owned),
    );
    for s in inputs.clone() {
        let quoted = serde_json::to_string(&s).unwrap();
        inputs.push(quoted[1..quoted.len() - 1].into());
    }
    let mut encoded = vec![];
    let mut decoded = vec![];
    for (s, (quoted, value)) in inputs.iter().zip(native(&inputs)) {
        let args = &[c::Value::Str(s.as_str().into())];
        assert_eq!(
            encode.execute(c::FunctionId(0), args, 1_000_000).unwrap(),
            c::Value::String(quoted.as_str().into())
        );
        assert_eq!(
            decode.execute(c::FunctionId(0), args, 1_000_000).unwrap(),
            c::Value::Option {
                payload: c::OptionPayload::String,
                value: value
                    .as_deref()
                    .map(|s| std::sync::Arc::new(c::Value::String(s.into())))
            }
        );
        encoded.push(json!([s, quoted]));
        decoded.push(json!([s, value.map(|value| json!({"value":value}))]));
    }
    node(&encode, encoded);
    node(&decode, decoded);
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn replacement_and_split_refuse_mutations() {
    let mut original: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut check = |name: &str, edit: fn(&mut Value)| {
        let path = &["todomvc", "json", name];
        let body = function_body(&mut original, path);
        let backup = body.clone();
        if name == "encode_text" {
            edit(
                &mut body[11]["kind"]["Loop"]["statements"][4]["kind"]["Switch"]["branches"][0]["statements"],
            );
        } else {
            edit(&mut body[8]["kind"]["Loop"]["statements"]);
        }
        let source: l::Source = serde_json::from_value(original.clone()).unwrap();
        assert!(lower(&source, name).is_err());
        *function_body(&mut original, path) = backup;
    };
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["regions"][1] =
            json!({"Body":99999})
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"][0]["Untagged"]["Ref"]
            [2] = json!("Mut")
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["call"]["args"][0]["Move"]["kind"]["Local"] = json!(17)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"]
            .as_array_mut()
            .unwrap()
            .swap(0, 1)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["kind"]["Fun"] =
            json!(0)
    });
    check("encode_text", |b| {
        b[40]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["on_unwind"]["statements"]
            [0]["kind"] = json!("Return")
    });
    check("encode_text", |b| {
        b[44]["kind"]["Drop"]["on_unwind"]["statements"][0]["kind"] = json!("Return")
    });
    check("encode_text", |b| {
        b[45]["kind"]["Assign"][1]["Use"][0]["Move"]["kind"]["Local"] = json!(9)
    });
    check("encode_text", |b| {
        b[26]["kind"]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]["kind"]
            ["Local"] = json!(20)
    });
    check("decode_escapes", |b| {
        b[9]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][1]["Field"][1] =
            json!(2)
    });
    check("decode_escapes", |b| {
        b[11]["kind"]["Assign"][1]["Use"][0]["Copy"][0]["kind"]["Projection"][0]["kind"]["Projection"]
            [1]["Field"][0] = json!(0)
    });
    check("decode_escapes", |b| {
        b[5]["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["trait_refs"] = json!([])
    });
}
