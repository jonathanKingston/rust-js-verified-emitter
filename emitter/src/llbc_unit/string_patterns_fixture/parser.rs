use super::*;

// Observe a private optional parse result through a scalar/text adapter.
// The parser and all its callees are still lowered from the original LLBC.
fn observe(source: &l::Source, name: &str, field: usize) -> (c::CompilationUnit, c::FunctionId) {
    use crate::llbc_unit::revised_todo_leaves_fixture::inst;
    use c::{
        Block, BlockId, Edge, Function, FunctionId, Operation as Op, Terminator as End, Type,
        ValueId as Id,
    };
    let mut p = lower(source, name).unwrap();
    let Type::OptionalRecord(record) = p.functions[0].result else {
        panic!("expected a private optional product")
    };
    let payload = c::OptionPayload::of(p.records[record.0].fields[field].ty).unwrap();
    let adapter = FunctionId(p.functions.len());
    let edge = |n| Edge {
        target: BlockId(n),
        arguments: vec![],
    };
    p.functions.push(Function {
        parameters: vec![Type::Str],
        result: Type::Option(payload),
        blocks: vec![
            Block {
                parameters: vec![(Id(0), Type::Str)],
                instructions: vec![inst(
                    1,
                    Op::Call {
                        function: FunctionId(0),
                        arguments: vec![Id(0)],
                    },
                )],
                terminator: End::MatchOptionalRecord {
                    option: Id(1),
                    some: edge(1),
                    none: edge(2),
                },
            },
            Block {
                parameters: vec![(Id(2), Type::Record(record))],
                instructions: vec![
                    inst(
                        3,
                        Op::RecordField {
                            record: Id(2),
                            field,
                        },
                    ),
                    inst(4, Op::OptionSome(Id(3))),
                ],
                terminator: End::Return(Id(4)),
            },
            Block {
                parameters: vec![],
                instructions: vec![inst(5, Op::OptionNone(payload))],
                terminator: End::Return(Id(5)),
            },
        ],
    });
    (
        c::CompilationUnit::validate_with_hosts(
            p.functions,
            vec![c::Export {
                name: "run".into(),
                function: adapter,
            }],
            c::Boundary::CheckedRustText,
            source.translated.pointer_width().unwrap(),
            p.records,
            p.enums,
            vec![],
        )
        .unwrap(),
        adapter,
    )
}
fn verify_parser(source: &l::Source, name: &str, cases: &[(String, Option<(Value, String)>)]) {
    for field in 0..2 {
        let (unit, adapter) = observe(source, name, field);
        let payload = if field == 0 && name != "decode_text" {
            c::OptionPayload::UInt(c::UInt::U32)
        } else {
            c::OptionPayload::String
        };
        let mut expected = vec![];
        for (input, pair) in cases {
            let result = pair
                .as_ref()
                .map(|(a, b)| if field == 0 { a.clone() } else { json!(b) });
            let value = result.as_ref().map(|v| {
                std::sync::Arc::new(if let Some(s) = v.as_str() {
                    c::Value::String(s.into())
                } else {
                    c::Value::UInt {
                        ty: c::UInt::U32,
                        value: v.as_u64().unwrap(),
                    }
                })
            });
            assert_eq!(
                unit.execute(adapter, &[c::Value::Str(input.as_str().into())], 1_000_000)
                    .unwrap(),
                c::Value::Option { payload, value },
                "{input:?}"
            );
            expected.push(json!([input, result.map(|value| json!({"value":value}))]));
        }
        node(&unit, expected);
    }
}
#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn borrowed_text_and_owned_remainder() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut cases = vec![];
    for input in [
        "",
        "🚀",
        "\"\\",
        "a\\\"b",
        "\\\n",
        "\u{0}\u{1f}\r",
        "$&",
        "\\\\\\",
        "💡e\u{301}",
        "\\\"\\\\\"",
    ] {
        for rest in ["", ",\"next\":12", "🚀\\"] {
            cases.push((
                serde_json::to_string(input).unwrap() + rest,
                Some((json!(input), rest.to_owned())),
            ));
        }
    }
    for s in [
        "",
        "bad",
        "\"",
        "\"\\\"",
        "\"\\q\"",
        "\"\\u000A\"",
        "\"\\/\"",
        "\"\\uD800\"",
    ] {
        cases.push((s.to_owned(), None))
    }
    verify_parser(&source, "decode_text", &cases);
    verify_parser(
        &source,
        "decode_bool",
        &[
            ("true".into(), Some((json!(1), "".into()))),
            ("false🚀".into(), Some((json!(0), "🚀".into()))),
            ("".into(), None),
            ("False".into(), None),
        ],
    );
}

#[test]
#[ignore = "requires the saved revised LLBC and bindings"]
fn checked_number_tail() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let mut cases = vec![];
    for input in [
        "",
        "x",
        "0",
        "0🚀",
        "00",
        "01",
        "13]",
        "12345",
        "4294967295.",
        "4294967296",
        "12345678901234",
        "１２3",
    ] {
        let count = input.bytes().take_while(u8::is_ascii_digit).count();
        let (digits, rest) = input.split_at(count);
        let result = digits
            .parse::<u32>()
            .ok()
            .filter(|_| count == 1 || !digits.starts_with('0'))
            .map(|n| (json!(n), rest.to_owned()));
        cases.push((input.to_owned(), result));
    }
    verify_parser(&source, "decode_number", &cases);
}
