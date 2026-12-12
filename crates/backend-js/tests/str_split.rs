use backend_js::lower_unit;
use core_ir::*;
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
    sync::Arc,
};
const PAIR: RecordId = RecordId(0);
fn layout() -> RecordLayout {
    RecordLayout {
        fields: ["left", "right"]
            .map(|name| RecordField {
                name: name.into(),
                ty: Type::String,
            })
            .into(),
    }
}
fn f(index: Option<usize>) -> Function {
    let inst = |id, operation| Instruction {
        result: ValueId(id),
        operation,
    };
    let edge = |id| Edge {
        target: BlockId(id),
        arguments: vec![],
    };
    let (op, ty, select) = if let Some(field) = index {
        (
            Operation::StrSplitOnce {
                text: ValueId(0),
                delimiter: ValueId(1),
                pair: PAIR,
            },
            Type::Record(PAIR),
            Operation::RecordField {
                record: ValueId(3),
                field,
            },
        )
    } else {
        (
            Operation::StrStripSuffix {
                text: ValueId(0),
                suffix: ValueId(1),
            },
            Type::Str,
            Operation::StringFromStr(ValueId(3)),
        )
    };
    Function {
        parameters: vec![Type::Str, Type::Str],
        result: Type::Option(OptionPayload::String),
        blocks: vec![
            Block {
                parameters: vec![(ValueId(0), Type::Str), (ValueId(1), Type::Str)],
                instructions: vec![inst(2, op)],
                terminator: Terminator::MatchOptionalRecord {
                    option: ValueId(2),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(ValueId(3), ty)],
                instructions: vec![inst(4, select), inst(5, Operation::OptionSome(ValueId(4)))],
                terminator: Terminator::Return(ValueId(5)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(6, Operation::OptionNone(OptionPayload::String))],
                terminator: Terminator::Return(ValueId(6)),
            },
        ],
    }
}
fn unit(profile: PointerWidth, layout: RecordLayout) -> Result<CompilationUnit, UnitError> {
    CompilationUnit::validate_with_records(
        vec![f(None), f(Some(0)), f(Some(1))],
        ["suffix", "before", "after"]
            .iter()
            .enumerate()
            .map(|(i, name)| Export {
                name: (*name).into(),
                function: FunctionId(i),
            })
            .collect(),
        Boundary::CheckedRustText,
        profile,
        vec![layout],
    )
}
#[test]
fn split_checks_both_fields_and_arity() {
    for i in 0..3 {
        let mut l = layout();
        if i == 2 {
            l.fields.pop();
        } else {
            l.fields[i].ty = Type::Bool;
        }
        assert!(matches!(
            unit(PointerWidth::Bits32, l),
            Err(UnitError::Function { .. })
        ));
    }
}
fn literal(s: &str) -> String {
    let mut out = String::from("\"");
    for u in s.encode_utf16() {
        write!(out, "\\u{u:04x}").unwrap();
    }
    out.push('"');
    out
}
#[test]
fn suffix_and_first_split_match_native_strings() {
    let values = [
        "", "a", "aa", "aaaaa", "aba", "ababa", "a\0a", "\0", "🚀🚀", "🚀", "🚁", "é", "e\u{301}",
        "\\", "\\\\", "$&", "\"", ".*", "x.*y.*",
    ];
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(profile, layout()).unwrap();
        let js = lower_unit(&unit).unwrap();
        assert_eq!(js.source(), lower_unit(&unit).unwrap().source());
        let mut code = format!(
            "import assert from 'node:assert/strict';const m=await import('data:text/javascript,'+encodeURIComponent({}));\n",
            literal(js.source())
        );
        for text in values {
            for pattern in values {
                let pair = text.split_once(pattern);
                for (i, (name, expected)) in [
                    ("suffix", text.strip_suffix(pattern)),
                    ("before", pair.map(|p| p.0)),
                    ("after", pair.map(|p| p.1)),
                ]
                .into_iter()
                .enumerate()
                {
                    let result = unit
                        .execute(
                            FunctionId(i),
                            &[Value::Str(text.into()), Value::Str(pattern.into())],
                            16,
                        )
                        .unwrap();
                    assert_eq!(
                        result,
                        Value::Option {
                            payload: OptionPayload::String,
                            value: expected.map(|s| Arc::new(Value::String(s.into())))
                        }
                    );
                    writeln!(
                        code,
                        "assert.deepEqual(m.{name}({},{}),{});",
                        literal(text),
                        literal(pattern),
                        expected
                            .map_or("null".to_string(), |s| format!("{{value:{}}}", literal(s)))
                    )
                    .unwrap();
                }
            }
        }
        code.push_str(
            r#"for(const f of Object.values(m)){
            for(const bad of [0,null,"\ud800","\udfff",new String("")]){
                assert.throws(()=>f("",bad));assert.throws(()=>f(bad,""));
            }
        }"#,
        );
        let mut node = Command::new("node")
            .args(["--input-type=module"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        node.stdin
            .take()
            .unwrap()
            .write_all(code.as_bytes())
            .unwrap();
        assert!(node.wait().unwrap().success());
    }
}
