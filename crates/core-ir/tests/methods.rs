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
