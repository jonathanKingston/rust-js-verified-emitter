use core_ir::*;
use std::sync::Arc;

const U32: Type = Type::UInt(UInt::U32);
const PAYLOAD: OptionPayload = OptionPayload::UInt(UInt::U32);
fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}

fn binary(op: Arithmetic, left: Type, right: Type) -> Function {
    Function {
        parameters: vec![left, right],
        result: Type::Option(PAYLOAD),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), left), (ValueId(1), right)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::CheckedU32 {
                    op,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}

#[test]
fn checked_methods_require_u32_and_preserve_presence_on_both_profiles() {
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for op in [
            Arithmetic::Add,
            Arithmetic::Sub,
            Arithmetic::Mul,
            Arithmetic::Div,
            Arithmetic::Rem,
        ] {
            for wrong in [
                Type::Bool,
                Type::Option(PAYLOAD),
                Type::UInt(UInt::Usize),
                Type::UInt(UInt::U8),
            ] {
                for (l, r) in [(wrong, U32), (U32, wrong)] {
                    assert!(matches!(
                        binary(op, l, r).validate(profile),
                        Err(ValidationError::TypeMismatch { .. })
                    ));
                }
            }
            let f = binary(op, U32, U32).validate(profile).unwrap();
            let edges = [0u32, 1, 2, 65535, 65536, u32::MAX];
            for a in edges {
                for b in edges {
                    let result = match op {
                        Arithmetic::Add => a.checked_add(b),
                        Arithmetic::Sub => a.checked_sub(b),
                        Arithmetic::Mul => a.checked_mul(b),
                        Arithmetic::Div => a.checked_div(b),
                        Arithmetic::Rem => a.checked_rem(b),
                    };
                    assert_eq!(
                        f.execute(&[word(a), word(b)]),
                        Ok(Value::Option {
                            payload: PAYLOAD,
                            value: result.map(|n| Arc::new(word(n))),
                        })
                    );
                }
            }
        }
    }
}

#[test]
fn signed_methods_return_none_without_traps_and_require_signed_operands() {
    use Arithmetic::*;
    let checked = |op, a, b| {
        let mut f = binary(op, a, b);
        f.result = Type::Option(OptionPayload::I32);
        f.blocks[0].instructions[0].operation = Operation::Numeric(Numeric::TryI32 {
            op,
            left: ValueId(0),
            right: ValueId(1),
        });
        f
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for (op, a, b, expected) in [
            (Add, i32::MAX, 1, None),
            (Sub, 0, i32::MIN, None),
            (Sub, i32::MIN, 1, None),
            (Mul, 65536, 32768, None),
            (Mul, -65536, 32768, Some(i32::MIN)),
            (Div, i32::MIN, -1, None),
            (Rem, i32::MIN, -1, None),
            (Rem, 3, 0, None),
            (Div, 1, 0, None),
            (Rem, -6, 3, Some(0)),
            (Div, -7, 3, Some(-2)),
        ] {
            let f = checked(op, Type::I32, Type::I32).validate(profile).unwrap();
            assert_eq!(
                f.execute(&[Value::I32(a), Value::I32(b)]),
                Ok(Value::Option {
                    payload: OptionPayload::I32,
                    value: expected.map(|v| Arc::new(Value::I32(v)))
                })
            );
            for (x, y) in [(U32, Type::I32), (Type::I32, Type::F64), (Type::I32, U32)] {
                assert!(matches!(
                    checked(op, x, y).validate(profile),
                    Err(ValidationError::TypeMismatch { .. })
                ));
            }
        }
    }
}
