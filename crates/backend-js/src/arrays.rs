//! Private flat immutable arrays; no public admission or unchecked dynamic keys.
use core_ir::Type;
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

pub(crate) fn accepted(ty: Type) -> bool {
    matches!(ty, Type::Array { length, .. } if u32::try_from(length).is_ok())
}
pub(crate) fn length(ty: Type) -> u32 {
    let Type::Array { length, .. } = ty else {
        unreachable!("validated array fact")
    };
    u32::try_from(length).expect("array length admitted before construction")
}

/// Return a dense independent array. Every read/write carries a checked token;
/// zero-length copies return [] without executing an index check. Private input
/// shape and element representation are guaranteed by validated closed Core.
pub(crate) fn copy_helper(
    m: &mut ModuleBuilder,
    name: &Symbol,
    length: u32,
) -> Result<Stmt, BuildError> {
    let source = m.symbol("source")?;
    let output = m.symbol("copy")?;
    let position = m.symbol("position")?;
    let index = m.numeric_index("index")?;
    Ok(Stmt::function(
        name,
        vec![source.clone()],
        vec![
            Stmt::constant(&output, Expr::record(vec![])),
            Stmt::mutable(&position, Expr::number(0)?),
            Stmt::while_(
                Expr::binary(
                    Binary::Less,
                    Expr::local(&position),
                    Expr::number(u64::from(length))?,
                ),
                vec![
                    Stmt::checked_index(&index, Expr::local(&position), length),
                    Stmt::indexed_write(&output, &index, Expr::indexed_read(&source, &index)),
                    Stmt::assign(
                        &position,
                        Expr::binary(Binary::Add, Expr::local(&position), Expr::number(1)?),
                    ),
                ],
            ),
            Stmt::return_(Expr::local(&output)),
        ],
    ))
}
