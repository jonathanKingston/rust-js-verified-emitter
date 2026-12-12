use core_ir::*;

fn expr(args: &[Type], result: Type, operation: Operation) -> Function {
    let id = ValueId(args.len());
    Function {
        parameters: args.to_vec(),
        result,
        blocks: vec![Block {
            parameters: args
                .iter()
                .enumerate()
                .map(|(i, ty)| (ValueId(i), *ty))
                .collect(),
            instructions: vec![Instruction {
                result: id,
                operation,
            }],
            terminator: Terminator::Return(id),
        }],
    }
}

fn float(x: f64) -> Value {
    Value::F64(x.to_bits())
}

#[test]
fn signed_order_and_ieee_comparisons_use_values_instead_of_bits() {
    let compare = |ty, op| Operation::Compare {
        ty,
        op,
        left: ValueId(0),
        right: ValueId(1),
    };
    for profile in [PointerWidth::Bits32, PointerWidth::Bits64] {
        assert_ne!(float(-0.0), float(0.0));
        for (ty, op, a, b, expected) in [
            (
                Type::I32,
                Comparison::Less,
                Value::I32(-1),
                Value::I32(0),
                true,
            ),
            (Type::F64, Comparison::Equal, float(-0.0), float(0.0), true),
            (
                Type::F64,
                Comparison::NotEqual,
                float(f64::NAN),
                float(f64::NAN),
                true,
            ),
            (
                Type::F64,
                Comparison::LessEqual,
                float(f64::NAN),
                float(f64::INFINITY),
                false,
            ),
        ] {
            let f = expr(&[ty, ty], Type::Bool, compare(ty, op))
                .validate(profile)
                .unwrap();
            assert_eq!(f.execute(&[a, b]), Ok(Value::Bool(expected)));
            assert!(matches!(
                expr(&[ty, Type::UInt(UInt::U32)], Type::Bool, compare(ty, op)).validate(profile),
                Err(ValidationError::TypeMismatch { .. })
            ));
        }
    }
}
