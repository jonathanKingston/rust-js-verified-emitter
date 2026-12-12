//! Ordinary signed operations are checked, including negation (0 - x).
//! The wrapping and Option-returning methods are separate source operations.
use super::{
    Arithmetic, Trap, Type, UInt, ValidationError, Value, ValueId, WordOp, expect, lookup,
};
use std::collections::BTreeMap;

const U32: Type = Type::UInt(UInt::U32);

#[derive(Debug, Clone, Copy)]
pub enum Numeric {
    Float64 {
        op: Arithmetic,
        left: ValueId,
        right: ValueId,
    },
    NegF64(ValueId),
    /// Truncate toward zero and saturate. NaN maps to zero.
    Saturate {
        value: ValueId,
        target: Type,
    },
    /// Inherent checked_* methods return None for either arithmetic
    /// error. Ordinary checked binary operators keep their trap behavior.
    TryI32 {
        op: Arithmetic,
        left: ValueId,
        right: ValueId,
    },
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
            (Type::I32, U32 | Type::I32)
                | (Type::UInt(UInt::U8 | UInt::U32), Type::I32)
                | (
                    Type::UInt(UInt::U8 | UInt::U32) | Type::I32 | Type::F64,
                    Type::F64
                )
        )
    }

    pub(super) fn validate(self, local: &BTreeMap<ValueId, Type>) -> Result<Type, ValidationError> {
        match self {
            Self::Float64 { left, right, .. } => {
                expect(local, left, Type::F64)?;
                expect(local, right, Type::F64)?;
                Ok(Type::F64)
            }
            Self::NegF64(value) => {
                expect(local, value, Type::F64)?;
                Ok(Type::F64)
            }
            Self::Saturate { value, target } => {
                expect(local, value, Type::F64)?;
                matches!(target, U32 | Type::I32)
                    .then_some(target)
                    .ok_or(ValidationError::InvalidCast)
            }
            Self::TryI32 { left, right, .. } => {
                expect(local, left, Type::I32)?;
                expect(local, right, Type::I32)?;
                Ok(Type::Option(super::OptionPayload::I32))
            }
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
        let float = |id| match values[&id] {
            Value::F64(bits) => f64::from_bits(bits),
            _ => unreachable!("validated f64 operand"),
        };
        let signed = |id| match values[&id] {
            Value::I32(x) => x,
            _ => unreachable!("validated i32 operand"),
        };
        let word = |x: u32| Value::UInt {
            ty: UInt::U32,
            value: x.into(),
        };
        Ok(match self {
            Self::Float64 { op, left, right } => {
                let (x, y) = (float(left), float(right));
                let value = match op {
                    Arithmetic::Add => x + y,
                    Arithmetic::Sub => x - y,
                    Arithmetic::Mul => x * y,
                    Arithmetic::Div => x / y,
                    Arithmetic::Rem => x % y,
                };
                Value::F64(value.to_bits())
            }
            Self::NegF64(value) => Value::F64((-float(value)).to_bits()),
            Self::Saturate { value, target } => match target {
                Type::I32 => Value::I32(float(value) as i32),
                U32 => word(float(value) as u32),
                _ => unreachable!("validated saturation target"),
            },
            Self::TryI32 { op, left, right } | Self::CheckedI32 { op, left, right } => {
                let (x, y) = (signed(left), signed(right));
                let result = match op {
                    Arithmetic::Add => x.checked_add(y),
                    Arithmetic::Sub => x.checked_sub(y),
                    Arithmetic::Mul => x.checked_mul(y),
                    Arithmetic::Div => x.checked_div(y),
                    Arithmetic::Rem => x.checked_rem(y),
                };
                if matches!(self, Self::TryI32 { .. }) {
                    Value::Option {
                        payload: super::OptionPayload::I32,
                        value: result.map(|v| std::sync::Arc::new(Value::I32(v))),
                    }
                } else if matches!(op, Arithmetic::Div | Arithmetic::Rem) && y == 0 {
                    return Err(Trap::DivisionByZero);
                } else {
                    Value::I32(result.ok_or(Trap::Overflow)?)
                }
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
                (Value::I32(x), Type::F64) => Value::F64(f64::from(*x).to_bits()),
                (Value::UInt { value, .. }, Type::F64) => {
                    Value::F64(f64::from(*value as u32).to_bits())
                }
                (Value::F64(bits), Type::F64) => Value::F64(*bits),
                (Value::I32(x), U32) => word(*x as u32),
                (Value::I32(x), Type::I32) => Value::I32(*x),
                (Value::UInt { value, .. }, Type::I32) => Value::I32(*value as i32),
                _ => unreachable!("validated numeric cast"),
            },
        })
    }
}
