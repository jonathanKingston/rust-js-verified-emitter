//! Checked optional text arguments. Capture the public data property once.
//! Discriminant-only bodies must not observe the getter a second time.
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt, Symbol, Typeof};

pub(super) fn text_input(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    argument: &Symbol,
) -> Result<Expr, BuildError> {
    let guard = m.symbol("checkOptionalText")?;
    let input = m.symbol("input")?;
    let value = m.symbol("text")?;
    let field = m.admit_schema_field("value");
    decls.push(Stmt::function(
        &guard,
        vec![input.clone()],
        vec![
            Stmt::if_else(
                Expr::is_null(&input),
                vec![Stmt::return_(Expr::null())],
                vec![],
            ),
            Stmt::check_rust_value(Expr::typeof_is(Expr::local(&input), Typeof::Object)),
            Stmt::check_rust_value(Expr::logical_not(Expr::is_array(Expr::local(&input)))),
            Stmt::check_rust_value(Expr::schema_path_has_own(&input, &[], &field)),
            Stmt::constant(&value, Expr::schema_field_read(&input, &field)),
            Stmt::check_rust_value(Expr::well_formed_text(&value)),
            Stmt::return_(Expr::object(vec![("value".into(), Expr::local(&value))])?),
        ],
    ));
    Ok(Expr::call(Expr::local(&guard), vec![Expr::local(argument)]))
}
