//! Keep the borrowed suffix private. Convert only a selected Some to String.
use backend_js::{LoweringError, lower_unit};
use core_ir::*;
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn instruction(id: usize, operation: Operation) -> Instruction {
    Instruction {
        result: ValueId(id),
        operation,
    }
}
fn function() -> Function {
    let edge = |n| Edge {
        target: BlockId(n),
        arguments: vec![],
    };
    Function {
        parameters: vec![Type::Str, Type::Str],
        result: Type::Option(OptionPayload::String),
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::Str), (ValueId(1), Type::Str)],
                instructions: vec![instruction(
                    2,
                    Operation::StrStripPrefix {
                        text: ValueId(0),
                        prefix: ValueId(1),
                    },
                )],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(2),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(ValueId(3), Type::Str)],
                instructions: vec![
                    instruction(4, Operation::StringFromStr(ValueId(3))),
                    instruction(5, Operation::OptionSome(ValueId(4))),
                ],
                terminator: Terminator::Return(ValueId(5)),
            },
            Block {
                parameters: vec![],
                instructions: vec![instruction(6, Operation::OptionNone(OptionPayload::String))],
                terminator: Terminator::Return(ValueId(6)),
            },
        ],
    }
}
fn unit(f: Function, profile: PointerWidth) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate(
        vec![f],
        vec![Export {
            name: "strip".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustText,
        profile,
    )
}
#[test]
fn checked_prefix_has_no_borrowed_export_or_coercion() {
    for index in [0, 1] {
        let mut f = function();
        f.parameters[index] = Type::String;
        f.blocks[0].parameters[index].1 = Type::String;
        assert!(matches!(
            unit(f, PointerWidth::Bits64),
            Err(UnitError::Function { .. })
        ));
    }
    let mut leaked = function();
    leaked.result = Type::Option(OptionPayload::Str);
    leaked.blocks.truncate(1);
    leaked.blocks[0].terminator = Terminator::Return(ValueId(2));
    assert!(matches!(
        lower_unit(&unit(leaked, PointerWidth::Bits64).unwrap()),
        Err(LoweringError::UnsupportedSignature)
    ));
}

fn js_text(text: &str) -> String {
    let mut out = String::from("\"");
    for code in text.encode_utf16() {
        write!(out, "\\u{code:04x}").unwrap();
    }
    out.push('"');
    out
}

#[test]
fn literal_prefix_matches_rust_and_does_not_split_a_scalar() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(function(), profile).unwrap();
        let first = lower_unit(&unit).unwrap();
        assert_eq!(first.source(), lower_unit(&unit).unwrap().source());
        let words = [
            "",
            "a",
            "aa",
            "aab",
            "ab",
            "a\0b",
            "\0",
            "🚀",
            "🚀a",
            "🚁",
            "é",
            "e",
            "e\u{301}",
            "💡\u{200d}📝",
            "\"",
            "\\",
            "a.*",
            "\u{2028}",
            "{\"version\":",
            "{\"version\":1}",
        ];
        // Oxc outputs an export alias. Capture the namespace through a data URL.
        let mut code = String::from("import assert from 'node:assert/strict';\n");
        writeln!(
            code,
            "const {{strip}}=await import('data:text/javascript,'+encodeURIComponent({}));",
            js_text(first.source())
        )
        .unwrap();
        for text in words {
            for prefix in words {
                let expected = text.strip_prefix(prefix);
                let actual = unit
                    .execute(
                        FunctionId(0),
                        &[Value::Str(text.into()), Value::Str(prefix.into())],
                        16,
                    )
                    .unwrap();
                assert_eq!(
                    actual,
                    Value::Option {
                        payload: OptionPayload::String,
                        value: expected.map(|x| std::sync::Arc::new(Value::String(x.into())))
                    }
                );
                let result =
                    expected.map_or("null".to_string(), |x| format!("{{value:{}}}", js_text(x)));
                writeln!(
                    code,
                    "assert.deepEqual(strip({},{}),{});",
                    js_text(text),
                    js_text(prefix),
                    result
                )
                .unwrap();
            }
        }
        code.push_str(
            r#"
            for (const invalid of [0,undefined,null,'\ud800','\udfff',new String('abc')]) {
                assert.throws(()=>strip(invalid,''));
                assert.throws(()=>strip('',invalid));
            }
        "#,
        );
        let mut child = Command::new("node")
            .args(["--input-type=module"])
            .stdin(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(code.as_bytes())
            .unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
                .chars()
                .take(1000)
                .collect::<String>()
        );
    }
}
