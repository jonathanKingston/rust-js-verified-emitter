//! Typed Core oracle for the real counter LLBC and its two foreign effects.
use core_ir::{ExecutionError, Host, HostCapability, HostFailure, UInt, Value};
use std::{env, fs};

// Link the unchanged Rust render body against deterministic test hosts.
#[path = "../../src/host.rs"]
pub mod fixture;
thread_local! {
    static NATIVE: std::cell::RefCell<Vec<Vec<Value>>> = const { std::cell::RefCell::new(Vec::new()) };
}

#[unsafe(export_name = "format_count")]
pub fn checked_format(count: u32) -> &'static str {
    NATIVE.with_borrow_mut(|log| log.push(vec![number(count)]));
    match count {
        0 => "🌱\x000",
        17 => "🌱\x0017",
        u32::MAX => "🌱\x004294967295",
        _ => panic!("unexpected count"),
    }
}

#[unsafe(export_name = "set_element_text")]
pub fn checked_setter(id: &str, text: &str) {
    NATIVE.with_borrow_mut(|log| log.push(vec![Value::Str(id.into()), Value::Str(text.into())]));
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Success,
    BadText,
    ThrowFormat,
    ThrowSet,
}

struct Replay {
    mode: Mode,
    count: u32,
    calls: usize,
}
fn number(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}
fn formatted(n: u32) -> Value {
    Value::Str(format!("🌱\0{n}").into())
}
impl Host for Replay {
    fn call(&mut self, cap: &HostCapability, args: &[Value]) -> Result<Value, HostFailure> {
        self.calls += 1;
        match self.calls {
            1 => {
                assert_eq!(cap.name, "format_count");
                assert_eq!(args, [number(self.count)]);
                match self.mode {
                    Mode::BadText => Ok(Value::Bool(false)),
                    Mode::ThrowFormat => Err(HostFailure {
                        message: "formatter".into(),
                    }),
                    _ => Ok(formatted(self.count)),
                }
            }
            2 => {
                assert_eq!(cap.name, "set_element_text");
                assert_eq!(args, [Value::Str("count".into()), formatted(self.count)]);
                if self.mode == Mode::ThrowSet {
                    Err(HostFailure {
                        message: "setter".into(),
                    })
                } else {
                    Ok(Value::Unit)
                }
            }
            _ => panic!("unexpected repeated host call"),
        }
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let [input, manifest, bindings] = args.as_slice() else {
        return Err("expected INPUT MANIFEST BINDINGS".into());
    };
    let (unit, imports) = llbc_emit_js::compilation::compile_hosted_llbc(
        &fs::read(input)?,
        &fs::read(manifest)?,
        &fs::read(bindings)?,
    )?;
    let [export] = unit.exports() else {
        return Err("expected one export".into());
    };
    let id = |name: &str| {
        imports
            .iter()
            .find(|i| i.exported_name == name)
            .unwrap()
            .capability
    };
    assert_eq!(imports.len(), 2);
    for count in [0, 17, u32::MAX] {
        fixture::render(count);
        assert_eq!(
            NATIVE.take(),
            vec![
                vec![number(count)],
                vec![Value::Str("count".into()), formatted(count)]
            ]
        );
        for mode in [
            Mode::Success,
            Mode::BadText,
            Mode::ThrowFormat,
            Mode::ThrowSet,
        ] {
            let mut host = Replay {
                mode,
                count,
                calls: 0,
            };
            let result = unit.execute_with_host(
                export.function,
                &[number(count)],
                100,
                &mut unit.record_storage(),
                &mut host,
            );
            let failure = |name: &str, message: &str| {
                Err(ExecutionError::HostFailure {
                    capability: id(name),
                    error: HostFailure {
                        message: message.into(),
                    },
                })
            };
            let (expected, calls) = match mode {
                Mode::Success => (Ok(Value::Unit), 2),
                Mode::BadText => (Err(ExecutionError::HostResultShape(id("formatCount"))), 1),
                Mode::ThrowFormat => (failure("formatCount", "formatter"), 1),
                Mode::ThrowSet => (failure("setElementText", "setter"), 2),
            };
            assert_eq!((result, host.calls), (expected, calls));
        }
    }
    println!("3 native and 12 Core static-text host histories passed");
    Ok(())
}
