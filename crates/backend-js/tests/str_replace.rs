use backend_js::lower_unit;
use core_ir::*;
use std::{
    fmt::Write as _,
    io::Write as _,
    process::{Command, Stdio},
};

fn unit(profile: PointerWidth, parameters: Vec<Type>) -> Result<CompilationUnit, UnitError> {
    let input = parameters
        .iter()
        .enumerate()
        .map(|(i, &ty)| (ValueId(i), ty))
        .collect();
    CompilationUnit::validate(
        vec![Function {
            parameters,
            result: Type::String,
            blocks: vec![Block {
                parameters: input,
                instructions: vec![Instruction {
                    result: ValueId(3),
                    operation: Operation::StrReplace {
                        text: ValueId(0),
                        pattern: ValueId(1),
                        replacement: ValueId(2),
                    },
                }],
                terminator: Terminator::Return(ValueId(3)),
            }],
        }],
        vec![Export {
            name: "rewrite".into(),
            function: FunctionId(0),
        }],
        Boundary::CheckedRustText,
        profile,
    )
}
fn literal(s: &str) -> String {
    let mut out = String::from("\"");
    for code in s.encode_utf16() {
        write!(out, "\\u{code:04x}").unwrap();
    }
    out.push('"');
    out
}

#[test]
fn every_operand_is_borrowed_text() {
    for i in 0..3 {
        let mut types = vec![Type::Str; 3];
        types[i] = Type::String;
        assert!(matches!(
            unit(PointerWidth::Bits64, types),
            Err(UnitError::Function { .. })
        ));
    }
}

#[test]
fn literal_replacement_agrees_with_rust() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        let unit = unit(profile, vec![Type::Str; 3]).unwrap();
        let js = lower_unit(&unit).unwrap();
        assert_eq!(js.source(), lower_unit(&unit).unwrap().source());
        assert!(!js.source().contains(".replace"));
        let mut code = format!(
            "import assert from 'node:assert/strict';const {{rewrite}}=await import('data:text/javascript,'+encodeURIComponent({}));\n",
            literal(js.source())
        );
        let mut check = |text: &str, pat: &str, to: &str| {
            let expected = text.replace(pat, to);
            assert_eq!(
                unit.execute(
                    FunctionId(0),
                    &[
                        Value::Str(text.into()),
                        Value::Str(pat.into()),
                        Value::Str(to.into())
                    ],
                    16
                )
                .unwrap(),
                Value::String(expected.as_str().into())
            );
            writeln!(
                code,
                "assert.equal(rewrite({},{},{}),{});",
                literal(text),
                literal(pat),
                literal(to),
                literal(&expected)
            )
            .unwrap();
            expected
        };
        let corpus = [
            "",
            "a",
            "aaa",
            "aa",
            "ababa",
            "aba",
            "é",
            "e\u{301}",
            "🚀",
            "🚁🚀📝",
            "💡\u{200d}📝",
            "\u{2028}",
            "\\",
            "\"",
            "\0\n",
            ".*",
            "$&",
        ];
        for text in corpus {
            for pat in corpus {
                for to in ["", "🚀", "aa", "$&$$$1$`$'", "\\n"] {
                    check(text, pat, to);
                }
            }
        }
        let mut escaped = (0u8..32).map(char::from).collect::<String>() + "\"\\🚀";
        for ch in (0u8..32).map(char::from).chain(['"', '\\']).rev() {
            let to = match ch {
                '\u{8}' => "\\b".into(),
                '\t' => "\\t".into(),
                '\n' => "\\n".into(),
                '\u{c}' => "\\f".into(),
                '\r' => "\\r".into(),
                '"' | '\\' => format!("\\{ch}"),
                _ => format!("\\u{:04x}", ch as u32),
            };
            escaped = check(&escaped, &ch.to_string(), &to);
        }
        writeln!(code,r#"assert.equal({},JSON.stringify(String.fromCharCode(...Array.from({{length:32}},(_,i)=>i))+'"\\🚀').slice(1,-1));"#,literal(&escaped)).unwrap();
        code.push_str(r#"for (const bad of [null,0,{},new String("x"),"\ud800","\udfff"]) {
            for(let i=0;i<3;i++){const args=["","",""];args[i]=bad; assert.throws(()=>rewrite(...args));}
        }"#);
        let mut child = Command::new("node")
            .args(["--input-type=module"])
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
}
