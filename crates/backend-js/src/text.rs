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

pub(crate) fn replace_helper(
    m: &mut ModuleBuilder,
    declarations: &mut Vec<Stmt>,
) -> Result<Symbol, BuildError> {
    let function = m.symbol("replaceRustStr")?;
    let text = m.symbol("input")?;
    let pattern = m.symbol("pattern")?;
    let replacement = m.symbol("replacement")?;
    let output = m.symbol("output")?;
    let index = m.numeric_index("index")?;
    let code = m.symbol("unit")?;
    let rest = m.symbol("remaining")?;
    let found = m.symbol("found")?;
    let plus = |right| Expr::binary(Binary::Add, Expr::local(&output), right);
    // For an empty pattern, emit before each scalar and once at the end.
    // A low surrogate is the only noninitial code unit in well-formed text.
    let empty = vec![
        Stmt::for_each_index(
            &text,
            &index,
            vec![
                Stmt::constant(&code, Expr::text_code_unit(&text, &index)),
                Stmt::if_else(
                    Expr::logical_or(
                        Expr::binary(Binary::Less, Expr::local(&code), Expr::number(0xdc00)?),
                        Expr::binary(Binary::Greater, Expr::local(&code), Expr::number(0xdfff)?),
                    ),
                    vec![Stmt::assign(&output, plus(Expr::local(&replacement)))],
                    vec![],
                ),
                Stmt::assign(&output, plus(Expr::indexed_read(&text, &index))),
            ],
        ),
        Stmt::return_(plus(Expr::local(&replacement))),
    ];
    // A nonempty well-formed pattern always advances. Do not rescan inserted
    // text or interpret dollar substitutions in a replacement string.
    let body = vec![
        Stmt::mutable(&output, Expr::string("")),
        Stmt::if_else(
            Expr::binary(Binary::Equal, Expr::local(&pattern), Expr::string("")),
            empty,
            vec![],
        ),
        Stmt::mutable(&rest, Expr::local(&text)),
        Stmt::while_(
            Expr::boolean(true),
            vec![
                Stmt::constant(&found, Expr::text_index_of(&rest, &pattern)),
                Stmt::if_else(
                    Expr::binary(Binary::Less, Expr::local(&found), Expr::number(0)?),
                    vec![Stmt::return_(plus(Expr::local(&rest)))],
                    vec![],
                ),
                Stmt::assign(
                    &output,
                    Expr::binary(
                        Binary::Add,
                        plus(Expr::text_before_match(&rest, &found)),
                        Expr::local(&replacement),
                    ),
                ),
                Stmt::assign(&rest, Expr::text_after_match(&rest, &found, &pattern)),
            ],
        ),
    ];
    declarations.push(Stmt::function(
        &function,
        vec![text, pattern, replacement],
        body,
    ));
    Ok(function)
}
