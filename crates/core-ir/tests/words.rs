use core_ir::*;

fn unit(op: WordOp, left: Type, right: Type) -> Function {
    Function {
        parameters: vec![left, right],
        result: Type::UInt(UInt::U32),
        blocks: vec![Block {
            parameters: vec![(ValueId(0), left), (ValueId(1), right)],
            instructions: vec![Instruction {
                result: ValueId(2),
                operation: Operation::Word32 {
                    op,
                    left: ValueId(0),
                    right: ValueId(1),
                },
            }],
            terminator: Terminator::Return(ValueId(2)),
        }],
    }
}
fn word(n: u32) -> Value {
    Value::UInt {
        ty: UInt::U32,
        value: n.into(),
    }
}

#[test]
fn binary_words_require_two_exact_u32_and_check_the_original_shift_count() {
    let valid = Type::UInt(UInt::U32);
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        for op in [
            WordOp::And,
            WordOp::Or,
            WordOp::Xor,
            WordOp::Shl,
            WordOp::Shr,
        ] {
            for wrong in [Type::UInt(UInt::U8), Type::UInt(UInt::Usize), Type::Bool] {
                for (a, b) in [(valid, wrong), (wrong, valid)] {
                    assert!(matches!(
                        unit(op, a, b).validate(profile),
                        Err(ValidationError::TypeMismatch { .. })
                    ));
                }
            }
            let function = unit(op, valid, valid).validate(profile).unwrap();
            for a in [0u32, 1, 0x80000000, 0xaaaaaaaa, u32::MAX] {
                for b in [0u32, 1, 15, 31, 32, 33, u32::MAX] {
                    let result = match op {
                        WordOp::And => Some(a & b),
                        WordOp::Or => Some(a | b),
                        WordOp::Xor => Some(a ^ b),
                        WordOp::Shl => a.checked_shl(b),
                        WordOp::Shr => a.checked_shr(b),
                    };
                    assert_eq!(
                        function.execute(&[word(a), word(b)]),
                        result.map(word).ok_or(ExecutionError::Trap(Trap::Overflow))
                    );
                }
            }
        }
    }
}
