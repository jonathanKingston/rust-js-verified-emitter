use core_ir::{
    ExecutionError, FunctionId, Host, HostCapability, HostFailure, Trap, Type, UInt, Value,
};
use llbc_emit_js::compilation::compile_hosted_llbc_wire;

const MANIFEST: &[u8] = br#"{
    "roots": ["observe"], "exports": [{"name": "observe", "function": 0}],
    "boundary": "checked_rust_scalars"
}"#;
const BINDINGS: &[u8] = br#"{
    "imports": {
        "open_saved": ["./fixture-host.mjs", "open_saved"],
        "text_word": ["./fixture-host.mjs", "text_word"]
    },
    "host_signatures": {
        "open_saved": [["text"], "?{value:u32}"],
        "text_word": [["text"], "u32"]
    }
}"#;

struct FixtureHost {
    saved: Option<u32>,
    suffixes: Vec<String>,
}

fn word(value: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: u64::from(value),
    }
}

impl Host for FixtureHost {
    fn call(
        &mut self,
        capability: &HostCapability,
        arguments: &[Value],
    ) -> Result<Value, HostFailure> {
        match (capability.name.as_str(), arguments) {
            ("open_saved", [Value::Str(key)]) => {
                assert_eq!(key.as_ref(), "wire-and-storage");
                let Type::OptionalWireRecord(record) = capability.result else {
                    panic!("expected the checked wire shape");
                };
                Ok(Value::OptionalWireRecord {
                    record,
                    token: self.saved.map(u64::from),
                })
            }
            ("text_word", [Value::Str(suffix)]) => {
                self.suffixes.push(suffix.to_string());
                Ok(word(suffix.len().try_into().unwrap()))
            }
            (name, [Value::WireRecord { token, .. }]) if name.starts_with("@wire/") => {
                assert_eq!(Some(*token), self.saved.map(u64::from));
                Ok(word((*token).try_into().unwrap()))
            }
            _ => panic!("unexpected readonly value-branch host call {capability:?}"),
        }
    }
}

#[test]
#[ignore = "requires pinned Charon extractions for both pointer profiles"]
fn compiled_readonly_value_branch() {
    let stage =
        std::path::PathBuf::from(std::env::var_os("LLBC_READONLY_VALUE_BRANCH_FIXTURE").unwrap());
    for profile in ["host", "wasm32"] {
        let source = std::fs::read(stage.join(format!("{profile}.llbc"))).unwrap();
        let (unit, _) = compile_hosted_llbc_wire(&source, MANIFEST, BINDINGS).unwrap();
        for (saved, mode, suffix) in [
            (None, 0, Some("")),
            (None, 1, Some(" items")),
            (Some(0), 1, Some(" items")),
            (Some(u32::MAX - 1), 1, Some(" items")),
            (Some(u32::MAX), 0, Some("")),
            (Some(u32::MAX), 1, None),
        ] {
            let mut host = FixtureHost {
                saved,
                suffixes: vec![],
            };
            let result = unit.execute_with_host(
                FunctionId(0),
                &[word(mode)],
                500,
                &mut unit.record_storage(),
                &mut host,
            );
            match suffix {
                Some(text) => {
                    assert_eq!(result, Ok(word(text.len().try_into().unwrap())));
                    assert_eq!(host.suffixes, [text]);
                }
                None => {
                    assert_eq!(result, Err(ExecutionError::Trap(Trap::Overflow)));
                    assert!(host.suffixes.is_empty());
                }
            }
        }
    }
}
