use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt};

#[test]
fn imports_bind_once_before_the_body_and_count_references() {
    let mut module = ModuleBuilder::new();
    let first = module
        .import("./dom-checked.mjs", "dom_append", "host")
        .unwrap();
    let second = module
        .import("../browser/host.mjs", "formatCount", "host")
        .unwrap();
    let run = module.symbol("run").unwrap();
    let body = vec![Stmt::function(
        &run,
        vec![],
        vec![
            Stmt::expression(Expr::call(Expr::local(&first), vec![])),
            Stmt::return_(Expr::call(Expr::local(&first), vec![])),
        ],
    )];
    let output = module.finish(body, vec![("run".into(), run)]).unwrap();
    assert!(output.source().starts_with(
        "import { dom_append as $s0_host } from \"./dom-checked.mjs\";\n\
         import { formatCount as $s1_host } from \"../browser/host.mjs\";\n"
    ));
    assert!(output.scopes().unresolved.is_empty());
    let count = |name: &str| {
        output
            .scopes()
            .bindings
            .iter()
            .find(|b| b.name == name)
            .unwrap()
            .references
            .len()
    };
    assert_eq!(count(first.generated_name()), 2);
    assert_eq!(count(second.generated_name()), 0);
}

#[test]
fn import_specifiers_and_names_are_restricted() {
    let mut module = ModuleBuilder::new();
    for bad in [
        "dom.mjs",
        "/abs/dom.mjs",
        "https://example.com/dom.mjs",
        "./dom",
        "./dom.ts",
        "./.mjs",
        "./..mjs",
        "./a//dom.mjs",
        "./a/./dom.mjs",
        "./dom.mjs?x",
        "./d\"om.mjs",
        "./d'om.mjs",
        "./d\\om.mjs",
        "./dóm.mjs",
        "node:fs",
        "",
    ] {
        assert_eq!(
            module.import(bad, "x", "host").unwrap_err(),
            BuildError::InvalidSpecifier(bad.into()),
            "{bad}"
        );
    }
    for bad in ["", "1x", "a-b", "a b", "\"x"] {
        assert!(matches!(
            module.import("./dom.mjs", bad, "host"),
            Err(BuildError::InvalidName(_))
        ));
    }
    assert!(matches!(
        module.import("./dom.mjs", "x", "import"),
        Err(BuildError::InvalidName(_))
    ));
    module.import("./a/../dom.mjs", "default", "host").unwrap();
    module.import("./dom.mjs", "x", "host").unwrap();
    assert_eq!(
        module.import("./dom.mjs", "x", "again").unwrap_err(),
        BuildError::DuplicateImport("./dom.mjs#x".into())
    );
}

#[test]
fn imported_symbols_cannot_be_rebound_or_used_by_another_module() {
    let mut module = ModuleBuilder::new();
    let host = module.import("./dom.mjs", "x", "host").unwrap();
    assert!(matches!(
        module.finish(vec![Stmt::constant(&host, Expr::unit())], vec![]),
        Err(BuildError::DuplicateBinding(_))
    ));
    let mut first = ModuleBuilder::new();
    let foreign = first.import("./dom.mjs", "x", "host").unwrap();
    let mut second = ModuleBuilder::new();
    let run = second.symbol("run").unwrap();
    assert_eq!(
        second
            .finish(
                vec![Stmt::function(
                    &run,
                    vec![],
                    vec![Stmt::return_(Expr::local(&foreign))]
                )],
                vec![],
            )
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
}
