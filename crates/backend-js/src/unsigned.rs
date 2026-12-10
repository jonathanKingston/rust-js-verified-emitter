//! Canonical unsigned representation for validated, explicitly profiled Core.
//! Public guards admit without coercion. Private kernels require canonical inputs.
use core_ir::{PointerWidth, UInt};
use js_tooling::{Binary, BuildError, Expr, MAX_SAFE_INTEGER, ModuleBuilder, Stmt, Symbol};

fn bits(ty: UInt, profile: PointerWidth) -> u32 {
    match ty {
        UInt::U8 => 8,
        UInt::U32 => 32,
        UInt::Usize => match profile {
            PointerWidth::Bits32 => 32,
            PointerWidth::Bits64 => 64,
        },
    }
}

pub(crate) fn literal(value: u64) -> Result<Expr, BuildError> {
    if value <= MAX_SAFE_INTEGER {
        Expr::number(value)
    } else {
        Ok(Expr::bigint(u128::from(value)))
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CastKind {
    NumberU8,
    WideU8,
    WideU32,
}

pub(crate) fn cast_kind(source: UInt, target: UInt, profile: PointerWidth) -> Option<CastKind> {
    let source = bits(source, profile);
    let target = bits(target, profile);
    if source <= target {
        None // Same representation, including Number -0; no conversion required.
    } else if source == 64 {
        Some(if target == 8 {
            CastKind::WideU8
        } else {
            CastKind::WideU32
        })
    } else {
        Some(CastKind::NumberU8)
    }
}

pub(crate) fn cast_helper(
    module: &mut ModuleBuilder,
    name: &Symbol,
    kind: CastKind,
) -> Result<Stmt, BuildError> {
    let value = module.symbol("value")?;
    let modulus = if kind == CastKind::WideU32 {
        1u64 << 32
    } else {
        256
    };
    let mut body = vec![];
    if kind != CastKind::NumberU8 {
        let remainder = module.symbol("remainder")?;
        body.push(Stmt::if_else(
            Expr::is_bigint(&value),
            vec![
                Stmt::constant(
                    &remainder,
                    Expr::binary(
                        Binary::Rem,
                        Expr::local(&value),
                        Expr::bigint(u128::from(modulus)),
                    ),
                ),
                // The remainder is nonnegative and < 2^32 before conversion.
                Stmt::return_(Expr::number_from_bigint(&remainder)),
            ],
            vec![],
        ));
    }
    body.push(Stmt::return_(Expr::binary(
        Binary::Rem,
        Expr::local(&value),
        Expr::number(modulus)?,
    )));
    Ok(Stmt::function(name, vec![value], body))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum GuardKind {
    U8,
    Usize32,
    Usize64,
}
pub(crate) fn guard_kind(ty: UInt, profile: PointerWidth) -> GuardKind {
    match (ty, profile) {
        (UInt::U8, _) => GuardKind::U8,
        (UInt::Usize, PointerWidth::Bits32) => GuardKind::Usize32,
        (UInt::Usize, PointerWidth::Bits64) => GuardKind::Usize64,
        _ => unreachable!("u32 retains its established boundary"),
    }
}
pub(crate) fn guard_helper(
    module: &mut ModuleBuilder,
    name: &Symbol,
    kind: GuardKind,
) -> Result<Stmt, BuildError> {
    let value = module.symbol("value")?;
    let mut body = match kind {
        GuardKind::U8 => vec![Stmt::check_u8(&value)],
        GuardKind::Usize32 => vec![Stmt::check_usize32(&value)],
        GuardKind::Usize64 => vec![Stmt::if_else(
            Expr::is_bigint(&value),
            vec![
                // Validate the complete u64 range before any Number conversion.
                Stmt::check_usize_bigint64(&value),
                Stmt::if_else(
                    Expr::binary(
                        Binary::LessEqual,
                        Expr::local(&value),
                        Expr::bigint(u128::from(MAX_SAFE_INTEGER)),
                    ),
                    vec![Stmt::return_(Expr::number_from_bigint(&value))],
                    vec![],
                ),
            ],
            vec![Stmt::check_usize_number64(&value)],
        )],
    };
    body.push(Stmt::return_(Expr::local(&value)));
    Ok(Stmt::function(name, vec![value], body))
}
