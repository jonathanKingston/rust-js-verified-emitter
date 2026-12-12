//! Exercise the actual public roots in the Core interpreter. The JS histories
//! independently test the wrapper guards and live property observations.
use core_ir as c;
use llbc_emit_js::compilation::compile_hosted_llbc_external;

fn compile(env: &str, names: &[&str]) -> c::CompilationUnit {
    let bytes = std::fs::read(std::env::var_os(env).unwrap()).unwrap();
    let exports: Vec<_> = names
        .iter()
        .enumerate()
        .map(|(i, name)| serde_json::json!({"name":name,"function":i}))
        .collect();
    let manifest = serde_json::json!({
        "roots": names, "exports":exports, "boundary":"checked_rust_scalars",
    });
    let (unit, targets) = compile_hosted_llbc_external(
        &bytes,
        &serde_json::to_vec(&manifest).unwrap(),
        br#"{"imports":{},"host_signatures":{}}"#,
    )
    .unwrap();
    assert!(targets.imports.is_empty());
    assert_eq!(unit.external_abi(), targets.external.as_ref());
    unit
}

fn word(value: u64) -> c::Value {
    c::Value::UInt {
        ty: c::UInt::U32,
        value,
    }
}

fn handle(ty: c::Type, token: u64) -> c::Value {
    let c::Type::External(kind) = ty else {
        panic!("expected external handle")
    };
    c::Value::External(c::ExternalHandle::new(kind, token))
}

#[derive(Default)]
struct Rows {
    fail: bool,
    title: String,
    calls: Vec<String>,
}

impl c::Host for Rows {
    fn call(
        &mut self,
        cap: &c::HostCapability,
        args: &[c::Value],
    ) -> Result<c::Value, c::HostFailure> {
        let name = cap.name.rsplit('/').next().unwrap();
        self.calls.push(name.into());
        let token = |i: usize| match &args[i] {
            c::Value::External(h) => h.token(),
            _ => panic!("expected captured identity"),
        };
        Ok(match name {
            "edit_capture_guard" => {
                assert_eq!(token(0), 11);
                handle(cap.result, 12)
            }
            "edit_guard" => {
                assert_eq!(token(0), 12);
                assert_eq!(args[1], word(0));
                c::Value::Bool(true)
            }
            "edit_capture_index" => {
                assert_eq!(token(0), 11);
                handle(cap.result, 13)
            }
            "edit_index_mut" => {
                assert_eq!(token(0), 13);
                assert_eq!(args[1], word(0));
                handle(cap.result, 14)
            }
            "edit_read_id" => {
                assert_eq!(token(0), 14);
                handle(cap.result, 15)
            }
            "edit_compare_id" => {
                assert_eq!(token(0), 15);
                c::Value::Bool(args[1] == word(42))
            }
            "edit_write_title" => {
                assert_eq!(token(0), 14);
                let c::Value::String(text) = &args[1] else {
                    panic!("write requires owned text")
                };
                self.title = text.to_string();
                if self.fail {
                    return Err(c::HostFailure {
                        message: "late setter".into(),
                    });
                }
                c::Value::Unit
            }
            _ => panic!("unexpected effect {name}"),
        })
    }
}

#[test]
#[ignore = "requires standalone Charon extraction in LLBC_STANDALONE"]
fn text_loan_uses_the_captured_row_and_keeps_a_throwing_setter_write() {
    let unit = compile("LLBC_STANDALONE", &["edit", "dispatch"]);
    let edit = c::FunctionId(0);
    let model = handle(unit.signature(edit).unwrap().0[0], 11);
    let mut storage = unit.record_storage();
    let mut rows = Rows::default();
    let ignored = [
        model.clone(),
        word(u32::MAX.into()),
        word(42),
        c::Value::Str("title".into()),
    ];
    assert_eq!(
        unit.execute_with_host(c::FunctionId(1), &ignored, 200, &mut storage, &mut rows),
        Ok(c::Value::Bool(false))
    );
    assert!(rows.calls.is_empty());
    for fail in [false, true] {
        rows.fail = fail;
        rows.calls.clear();
        rows.title.clear();
        let args = [
            model.clone(),
            word(42),
            c::Value::Str(" \u{85}🦀\0e\u{301}\u{2003}".into()),
        ];
        let result = unit.execute_with_host(edit, &args, 200, &mut storage, &mut rows);
        if fail {
            assert!(
                matches!(result,Err(c::ExecutionError::HostFailure{error,..}) if error.message=="late setter")
            );
        } else {
            assert_eq!(result, Ok(c::Value::Bool(true)));
        }
        assert_eq!(rows.title, "🦀\0e\u{301}");
        assert_eq!(
            rows.calls,
            [
                "edit_capture_guard",
                "edit_guard",
                "edit_capture_index",
                "edit_index_mut",
                "edit_read_id",
                "edit_compare_id",
                "edit_write_title"
            ]
        );
    }
}

#[test]
#[ignore = "requires standalone JSON extraction in LLBC_STANDALONE_JSON"]
fn decode_matches_once_and_returns_owned_optional_rows() {
    let unit = compile("LLBC_STANDALONE_JSON", &["decode"]);
    let read = |text: &str| {
        unit.execute(c::FunctionId(0), &[c::Value::Str(text.into())], 100_000)
            .unwrap()
    };
    let input = r#"{"version":1,"next_id":2,"tasks":[{"id":1,"completed":true,"title":"🦀\n"}]}"#;
    for invalid in [
        "",
        "{}",
        &format!("{input} "),
        &input.replace(":1,", ":4294967296,"),
    ] {
        assert!(matches!(
            read(invalid),
            c::Value::Option { value: None, .. }
        ));
    }
    let c::Value::Option {
        value: Some(payload),
        ..
    } = read(input)
    else {
        panic!("expected Some")
    };
    let c::Value::Record(record) = payload.as_ref() else {
        panic!("expected snapshot")
    };
    let [version, next, c::Value::Vector { elements, .. }] = record.fields() else {
        panic!("snapshot shape")
    };
    assert_eq!((version, next), (&word(1), &word(2)));
    let [c::Value::Record(row)] = elements.as_ref() else {
        panic!("expected one row")
    };
    assert_eq!(
        row.fields(),
        [
            word(1),
            c::Value::Bool(true),
            c::Value::String("🦀\n".into())
        ]
    );
}
