//! Number operations on validated u32 symbols. Operands are already evaluated.
use core_ir::{Arithmetic, WordOp};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

fn guard(body: &mut Vec<Stmt>, condition: Expr) {
    body.push(Stmt::if_else(condition, vec![Stmt::rust_panic()], vec![]));
}

pub(super) fn bitwise(
    op: WordOp,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    if matches!(op, WordOp::Shl | WordOp::Shr) {
        // Check the original amount before JS masks it to five bits.
        guard(
            body,
            Expr::binary(Binary::GreaterEqual, Expr::local(b), Expr::number(32)?),
        );
    }
    let kind = match op {
        WordOp::And => Binary::BitAnd,
        WordOp::Or => Binary::BitOr,
        WordOp::Xor => Binary::BitXor,
        WordOp::Shl => Binary::ShiftLeft,
        WordOp::Shr => Binary::ShiftRightUnsigned,
    };
    let value = Expr::binary(kind, Expr::local(a), Expr::local(b));
    if op == WordOp::Shr {
        return Ok(value);
    }
    // The other four JS operators return signed int32.
    Ok(Expr::binary(
        Binary::ShiftRightUnsigned,
        value,
        Expr::number(0)?,
    ))
}

pub(super) fn arithmetic(
    m: &mut ModuleBuilder,
    op: Arithmetic,
    a: &Symbol,
    b: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    match op {
        Arithmetic::Mul => {
            // Every in-range product is exact in binary64. Larger products
            // round to at least 2^32 and must trap before any truncation.
            let product = m.symbol("product")?;
            body.push(Stmt::constant(
                &product,
                Expr::binary(Binary::Mul, Expr::local(a), Expr::local(b)),
            ));
            guard(
                body,
                Expr::binary(
                    Binary::Greater,
                    Expr::local(&product),
                    Expr::number(u32::MAX.into())?,
                ),
            );
            Ok(Expr::local(&product))
        }
        Arithmetic::Div | Arithmetic::Rem => {
            guard(
                body,
                Expr::binary(Binary::Equal, Expr::local(b), Expr::number(0)?),
            );
            let rem = Expr::binary(Binary::Rem, Expr::local(a), Expr::local(b));
            if op == Arithmetic::Rem {
                return Ok(rem);
            }
            // (a - a % b) / b has an exact integer numerator and quotient.
            // Return a zero dividend unchanged to preserve the JS sign of -0.
            let exact = Expr::binary(Binary::Sub, Expr::local(a), rem);
            Ok(Expr::conditional(
                Expr::binary(Binary::Equal, Expr::local(a), Expr::number(0)?),
                Expr::local(a),
                Expr::binary(Binary::Div, exact, Expr::local(b)),
            ))
        }
        _ => unreachable!("add and subtract have separate checked helpers"),
    }
}
