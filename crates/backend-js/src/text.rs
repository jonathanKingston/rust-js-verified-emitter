//! AST-built Rust text operations on an admitted primitive string.
use core_ir::RUST_WHITE_SPACE_RANGES;
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol};

pub(crate) fn trim_helper(
    module: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let whitespace = module.symbol("rustWhitespace")?;
    let character = module.symbol("character")?;
    let mut tests = Vec::new();
    for (first, last) in RUST_WHITE_SPACE_RANGES {
        let accepted = vec![Stmt::return_(Expr::boolean(true))];
        if first == last {
            tests.push(Stmt::if_else(
                Expr::binary(Binary::Equal, Expr::local(&character), Expr::string(first)),
                accepted,
                vec![],
            ));
        } else {
            tests.push(Stmt::if_else(
                Expr::binary(
                    Binary::GreaterEqual,
                    Expr::local(&character),
                    Expr::string(first),
                ),
                vec![Stmt::if_else(
                    Expr::binary(
                        Binary::LessEqual,
                        Expr::local(&character),
                        Expr::string(last),
                    ),
                    accepted,
                    vec![],
                )],
                vec![],
            ));
        }
    }
    tests.push(Stmt::return_(Expr::boolean(false)));
    declarations.push(Stmt::function(&whitespace, vec![character], tests));

    let function = module.symbol("trimRustStr")?;
    let input = module.symbol("input")?;
    let index = module.numeric_index("index")?;
    let unit = module.symbol("unit")?;
    let kept = module.symbol("kept")?;
    let pending = module.symbol("pendingWhitespace")?;
    let plus = |left: &Symbol, right: &Symbol| {
        Expr::binary(Binary::Add, Expr::local(left), Expr::local(right))
    };
    // Keep whitespace only once a later character proves it was interior.
    // Every whitespace scalar is a single UTF-16 unit; neither half of a
    // surrogate pair matches the predicate, so pairs survive intact.
    let body = vec![
        Stmt::mutable(&kept, Expr::string("")),
        Stmt::mutable(&pending, Expr::string("")),
        Stmt::for_each_index(
            &input,
            &index,
            vec![
                Stmt::constant(&unit, Expr::indexed_read(&input, &index)),
                Stmt::if_else(
                    Expr::call(Expr::local(&whitespace), vec![Expr::local(&unit)]),
                    vec![
                        Stmt::if_else(
                            Expr::binary(Binary::NotEqual, Expr::local(&kept), Expr::string("")),
                            vec![Stmt::assign(&pending, plus(&pending, &unit))],
                            vec![],
                        ),
                        Stmt::continue_(),
                    ],
                    vec![],
                ),
                Stmt::assign(
                    &kept,
                    Expr::binary(Binary::Add, plus(&kept, &pending), Expr::local(&unit)),
                ),
                Stmt::assign(&pending, Expr::string("")),
            ],
        ),
        Stmt::return_(Expr::local(&kept)),
    ];
    declarations.push(Stmt::function(&function, vec![input], body));
    Ok(function)
}
