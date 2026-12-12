use super::*;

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
        include_str!("../../../../browser-rust/todomvc/src/json.rs"),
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
