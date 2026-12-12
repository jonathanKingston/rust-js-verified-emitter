//! Shared source admission. The type on each operand is also checked
//! against its actual local, field or constant during preflight and lowering.
use super::{Result, c, l, ty};

pub(super) fn signed(value: &l::Constant) -> Result<i32> {
    let l::ConstantKind::Integer(l::IntegerConstant::Signed(width, text)) = &value.kind else {
        return Err("expected a signed i32 literal".into());
    };
    let n = text.parse::<i32>().map_err(|_| "invalid i32 literal")?;
    if width != "I32" || ty(value.ty.get())? != c::Type::I32 || n.to_string() != *text {
        return Err("mistyped or noncanonical i32 literal".into());
    }
    Ok(n)
}

pub(super) fn float(value: &l::Constant) -> Result<c::Value> {
    let l::ConstantKind::Float(f) = &value.kind else {
        return Err("expected a binary64 literal".into());
    };
    // Charon serializes the IEEE bits as a decimal u64. Its display text
    // is not the source of the floating-point value.
    let bits = f.bits.parse::<u64>().map_err(|_| "invalid f64 bits")?;
    if f.ty != "F64" || bits.to_string() != f.bits {
        return Err("mistyped or noncanonical f64 bits".into());
    }
    Ok(c::Value::F64(bits))
}

pub(super) enum Binary {
    Float(c::Arithmetic),
    Checked(c::Arithmetic),
    Word(c::WordOp),
}

impl Binary {
    pub(super) fn operation(self, left: c::ValueId, right: c::ValueId) -> c::Numeric {
        match self {
            Self::Float(op) => c::Numeric::Float64 { op, left, right },
            Self::Checked(op) => c::Numeric::CheckedI32 { op, left, right },
            Self::Word(op) => c::Numeric::SignedWord { op, left, right },
        }
    }
}

pub(super) fn binary(op: &l::BinaryOp, a: &l::Operand, b: &l::Operand) -> Option<Binary> {
    use c::Type::I32;
    use l::BinaryOp::*;
    use l::Overflow::{Panic, Ub, Wrap};
    const U32: c::Type = c::Type::UInt(c::UInt::U32);
    let types = (ty(a.ty()).ok()?, ty(b.ty()).ok()?);
    // Preserve the existing strict constant-count admission for u32.
    // Signed dynamic counts are checked before JS can mask them.
    if matches!(op, Shl(Panic) | Shr(Panic))
        && (matches!(types, (I32, I32 | U32))
            || (types == (U32, I32) && !matches!(b, l::Operand::Const(_))))
    {
        return Some(Binary::Word(if matches!(op, Shl(_)) {
            c::WordOp::Shl
        } else {
            c::WordOp::Shr
        }));
    }
    if types == (c::Type::F64, c::Type::F64) {
        return Some(Binary::Float(match op {
            Add(Wrap) => c::Arithmetic::Add,
            Sub(Wrap) => c::Arithmetic::Sub,
            Mul(Wrap) => c::Arithmetic::Mul,
            Div(Ub) => c::Arithmetic::Div,
            Rem(Ub) => c::Arithmetic::Rem,
            _ => return None,
        }));
    }
    if types != (I32, I32) {
        return None;
    }
    Some(match op {
        Add(Panic) => Binary::Checked(c::Arithmetic::Add),
        Sub(Panic) => Binary::Checked(c::Arithmetic::Sub),
        Mul(Panic) => Binary::Checked(c::Arithmetic::Mul),
        Div(Panic) => Binary::Checked(c::Arithmetic::Div),
        Rem(Panic) => Binary::Checked(c::Arithmetic::Rem),
        BitAnd => Binary::Word(c::WordOp::And),
        BitOr => Binary::Word(c::WordOp::Or),
        BitXor => Binary::Word(c::WordOp::Xor),
        _ => return None,
    })
}
