//! Synthetic interchange tests only; fresh source certificates live in the separate harness.
use core_ir::{Comparison, ExecutionError, FunctionId, Operation, Type, UInt, Value};
use llbc_emit_js::compilation;
use serde_json::{Value as Json, json};
fn compile(parameters: Json, result: &str, body: Json) -> Result<core_ir::CompilationUnit, String> {
    compilation::compile("aeneas",&serde_json::to_vec(&json!({"version":1,"functions":[{"name":"fixed","parameters":parameters,"result":result,"body":body}]})).unwrap(),&serde_json::to_vec(&json!({"roots":["fixed"],"exports":[{"name":"run","function":0}],"boundary":"checked_rust_scalars"})).unwrap())
}
fn uint(ty: UInt, value: u64) -> Value {
    Value::UInt { ty, value }
}
#[test]
fn exact_byte_literals_and_all_fixed_cast_pairs_match_native_integer_casts() {
    for (source, target) in [("u8", "u8"), ("u8", "u32"), ("u32", "u8"), ("u32", "u32")] {
        let unit = compile(
            json!([source]),
            target,
            json!(["ret", ["cast", target, ["param", 0]]]),
        )
        .unwrap();
        let source_ty = if source == "u8" { UInt::U8 } else { UInt::U32 };
        let target_ty = if target == "u8" { UInt::U8 } else { UInt::U32 };
        for n in (0..=255).chain([256, 65535, 0x80000000, u32::MAX as u64]) {
            if source == "u8" && n > 255 {
                continue;
            }
            let expected = if target == "u8" {
                u64::from(n as u8)
            } else {
                u64::from(n as u32)
            };
            assert_eq!(
                unit.execute(FunctionId(0), &[uint(source_ty, n)], 100),
                Ok(uint(target_ty, expected))
            );
        }
    }
    for n in 0..=255 {
        let unit = compile(json!([]), "u8", json!(["ret", ["byte_literal", n]])).unwrap();
        assert_eq!(unit.execute(FunctionId(0), &[], 100), Ok(uint(UInt::U8, n)));
    }
}
#[test]
fn comparisons_reconstruct_operand_width_and_refuse_mixed_lanes() {
    for (tag, op) in [
        ("equal", Comparison::Equal),
        ("different", Comparison::NotEqual),
        ("less", Comparison::Less),
        ("less_equal", Comparison::LessEqual),
        ("greater", Comparison::Greater),
        ("greater_equal", Comparison::GreaterEqual),
    ] {
        let unit = compile(
            json!(["u8", "u8"]),
            "bool",
            json!(["ret", [tag, ["param", 0], ["param", 1]]]),
        )
        .unwrap();
        assert!(unit.functions()[0].ir().blocks.iter().flat_map(|b|&b.instructions).any(|i|matches!(i.operation,Operation::Compare{ty:Type::UInt(UInt::U8),op:actual,..} if actual==op)));
        for a in [0, 1, 127, 128, 254, 255] {
            for b in [0, 1, 127, 128, 254, 255] {
                let expected = match op {
                    Comparison::Equal => a == b,
                    Comparison::NotEqual => a != b,
                    Comparison::Less => a < b,
                    Comparison::LessEqual => a <= b,
                    Comparison::Greater => a > b,
                    Comparison::GreaterEqual => a >= b,
                };
                assert_eq!(
                    unit.execute(FunctionId(0), &[uint(UInt::U8, a), uint(UInt::U8, b)], 100),
                    Ok(Value::Bool(expected))
                );
            }
        }
        assert!(
            compile(
                json!(["u8", "u32"]),
                "bool",
                json!(["ret", [tag, ["param", 0], ["param", 1]]])
            )
            .is_err()
        );
    }
}
#[test]
fn unsupported_widths_casts_and_dead_byte_arithmetic_refuse() {
    for value in [json!(-1), json!(256), json!("1"), json!(1.5)] {
        assert!(compile(json!([]), "u8", json!(["ret", ["byte_literal", value]])).is_err());
    }
    for target in ["usize", "u16", "i32", "bool", "unit"] {
        assert!(
            compile(
                json!(["u8"]),
                "u8",
                json!(["ret", ["cast", target, ["param", 0]]])
            )
            .is_err()
        );
    }
    for source in ["usize", "u16", "i32"] {
        assert!(compile(json!([source]), source, json!(["ret", ["param", 0]])).is_err());
    }
    assert!(
        compile(
            json!(["bool"]),
            "u8",
            json!(["ret", ["cast", "u8", ["param", 0]]])
        )
        .is_err()
    );
    for tree in [
        json!(["add", ["param", 0], ["param", 0]]),
        json!([
            "bind",
            "u8",
            ["add", ["param", 0], ["param", 0]],
            ["ret", ["param", 0]]
        ]),
        json!([
            "branch",
            ["boolean", false],
            ["add", ["param", 0], ["param", 0]],
            ["ret", ["param", 0]]
        ]),
    ] {
        assert!(compile(json!(["u8"]), "u8", tree).is_err());
    }
    let unit = compile(json!(["u8"]), "u8", json!(["ret", ["param", 0]])).unwrap();
    assert_eq!(
        unit.execute(FunctionId(0), &[uint(UInt::U8, 256)], 100),
        Err(ExecutionError::ArgumentOutOfRange { index: 0 })
    );
}
