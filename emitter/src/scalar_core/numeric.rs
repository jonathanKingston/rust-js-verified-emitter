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

pub(super) enum Binary {
    Checked(c::Arithmetic),
    Word(c::WordOp),
}

impl Binary {
    pub(super) fn operation(self, left: c::ValueId, right: c::ValueId) -> c::Numeric {
        match self {
            Self::Checked(op) => c::Numeric::CheckedI32 { op, left, right },
            Self::Word(op) => c::Numeric::SignedWord { op, left, right },
        }
    }
}

pub(super) fn binary(op: &l::BinaryOp, a: &l::Operand, b: &l::Operand) -> Option<Binary> {
    use c::Type::I32;
    use l::BinaryOp::*;
    use l::Overflow::Panic;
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
