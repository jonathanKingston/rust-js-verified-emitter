//! Ordinary signed operations are checked, including negation (0 - x).
//! The wrapping and Option-returning methods are separate source operations.
use super::{
    Arithmetic, Trap, Type, UInt, ValidationError, Value, ValueId, WordOp, expect, lookup,
};
use std::collections::BTreeMap;

const U32: Type = Type::UInt(UInt::U32);

#[derive(Debug, Clone, Copy)]
pub enum Numeric {
    CheckedI32 {
        op: Arithmetic,
        left: ValueId,
        right: ValueId,
    },
    /// At least one operand is i32. Shifts may use a different count type.
    SignedWord {
        op: WordOp,
        left: ValueId,
        right: ValueId,
    },
    Cast {
        value: ValueId,
        target: Type,
    },
}

impl Numeric {
    /// Casts involving a signed or floating value. Unsigned-only casts keep
    /// their existing, separately profiled operation.
    pub fn accepts_cast(source: Type, target: Type) -> bool {
        matches!(
            (source, target),
            (Type::I32, U32 | Type::I32) | (Type::UInt(UInt::U8 | UInt::U32), Type::I32)
        )
    }

    pub(super) fn validate(self, local: &BTreeMap<ValueId, Type>) -> Result<Type, ValidationError> {
        match self {
            Self::CheckedI32 { left, right, .. } => {
                expect(local, left, Type::I32)?;
                expect(local, right, Type::I32)?;
                Ok(Type::I32)
            }
            Self::SignedWord { op, left, right } => {
                if matches!(op, WordOp::Shl | WordOp::Shr) {
                    if lookup(local, left)? == U32 {
                        expect(local, right, Type::I32)?;
                        return Ok(U32);
                    }
                    if lookup(local, right)? == U32 {
                        expect(local, left, Type::I32)?;
                        return Ok(Type::I32);
                    }
                }
                expect(local, left, Type::I32)?;
                expect(local, right, Type::I32)?;
                Ok(Type::I32)
            }
            Self::Cast { value, target } => Self::accepts_cast(lookup(local, value)?, target)
                .then_some(target)
                .ok_or(ValidationError::InvalidCast),
        }
    }

    pub(super) fn evaluate(self, values: &BTreeMap<ValueId, Value>) -> Result<Value, Trap> {
        let signed = |id| match values[&id] {
            Value::I32(x) => x,
            _ => unreachable!("validated i32 operand"),
        };
        let word = |x: u32| Value::UInt {
            ty: UInt::U32,
            value: x.into(),
        };
        Ok(match self {
            Self::CheckedI32 { op, left, right } => {
                let (x, y) = (signed(left), signed(right));
                let result = match op {
                    Arithmetic::Add => x.checked_add(y),
                    Arithmetic::Sub => x.checked_sub(y),
                    Arithmetic::Mul => x.checked_mul(y),
                    Arithmetic::Div | Arithmetic::Rem if y == 0 => {
                        return Err(Trap::DivisionByZero);
                    }
                    Arithmetic::Div => x.checked_div(y),
                    Arithmetic::Rem => x.checked_rem(y),
                };
                Value::I32(result.ok_or(Trap::Overflow)?)
            }
            Self::SignedWord { op, left, right } => {
                let amount = || match values[&right] {
                    Value::I32(x) => x as u32, // negative counts become >= 32
                    Value::UInt { value, .. } => value as u32,
                    _ => unreachable!("validated shift count"),
                };
                if let Value::UInt { value, .. } = values[&left] {
                    let x = value as u32;
                    return Ok(word(
                        match op {
                            WordOp::Shl => x.checked_shl(amount()),
                            WordOp::Shr => x.checked_shr(amount()),
                            _ => unreachable!("validated unsigned shift"),
                        }
                        .ok_or(Trap::Overflow)?,
                    ));
                }
                let x = signed(left);
                Value::I32(match op {
                    WordOp::And => x & signed(right),
                    WordOp::Or => x | signed(right),
                    WordOp::Xor => x ^ signed(right),
                    WordOp::Shl => x.checked_shl(amount()).ok_or(Trap::Overflow)?,
                    WordOp::Shr => x.checked_shr(amount()).ok_or(Trap::Overflow)?,
                })
            }
            Self::Cast { value, target } => match (&values[&value], target) {
                (Value::I32(x), U32) => word(*x as u32),
                (Value::I32(x), Type::I32) => Value::I32(*x),
                (Value::UInt { value, .. }, Type::I32) => Value::I32(*value as i32),
                _ => unreachable!("validated numeric cast"),
            },
        })
    }
}
