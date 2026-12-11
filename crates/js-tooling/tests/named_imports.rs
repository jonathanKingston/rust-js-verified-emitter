//! Restricted AST/ESM tooling evidence, not a host capability or effect proof.
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt};
use std::{
    fs,
    path::PathBuf,
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};
fn n(value: u64) -> Expr {
    Expr::number(value).unwrap()
}
#[test]
fn specifiers_and_export_names_stay_restricted() {
    for source in ["./dom-checked.mjs", "../fixture.js"] {
        let mut m = ModuleBuilder::new();
        let imported = m.import(source, "if", "item").unwrap();
        let module = m.finish(vec![], vec![("value".into(), imported)]).unwrap();
        assert!(module.scopes().unresolved.is_empty());
        assert_eq!(module.scopes().bindings.len(), 1);
        assert_eq!(module.scopes().bindings[0].references.len(), 1);
        // finish includes native AST/reparse ContentEq and a separate binding audit.
        assert!(module.source().starts_with("import { if as "));
    }
    let mut m = ModuleBuilder::new();
    for source in [
        "./quote\"';globalThis.injected=true;//\n\0🦀.mjs",
        "data:text/javascript,throw new Error('not evaluated')",
        "",
    ] {
        assert!(matches!(
            m.import(source, "if", "item"),
            Err(BuildError::InvalidSpecifier(_))
        ));
    }
    for name in ["", "x as y", "x.y", "\"x\"", "x;throw 1", "\\u0061", "🦀"] {
        assert!(matches!(
            m.import("./fixture.mjs", name, "item"),
            Err(BuildError::InvalidName(_))
        ));
    }
    for hint in ["", "if", "default", "x.y", "x;throw 1"] {
        assert!(matches!(
            m.import("./fixture.mjs", "value", hint),
            Err(BuildError::InvalidName(_))
        ));
    }
    let value = m.import("./fixture.mjs", "default", "item").unwrap();
    assert_eq!(value.generated_name(), "$s0_item");
}
#[test]
fn imports_are_module_visible_before_body_and_equal_hints_do_not_capture() {
    let mut m = ModuleBuilder::new();
    let local = m.symbol("item").unwrap();
    let a = m.import("./fixture.mjs", "value", "item").unwrap();
    assert!(matches!(
        m.import("./fixture.mjs", "value", "item"),
        Err(BuildError::DuplicateImport(_))
    ));
    let b = m.import("./fixture.mjs", "otherValue", "item").unwrap();
    assert_ne!(a.generated_name(), b.generated_name());
    assert_ne!(a.generated_name(), local.generated_name());
    let f = m.symbol("run").unwrap();
    let parameter = m.symbol("item").unwrap();
    let module = m
        .finish(
            vec![
                Stmt::constant(&local, Expr::local(&a)),
                Stmt::function(
                    &f,
                    vec![parameter.clone()],
                    vec![
                        Stmt::block(vec![Stmt::expression(Expr::local(&b))]),
                        Stmt::return_(Expr::local(&parameter)),
                    ],
                ),
            ],
            vec![("run".into(), f), ("value".into(), local)],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    assert_eq!(module.scopes().bindings.len(), 5);
    assert_eq!(
        module
            .source()
            .lines()
            .filter(|line| line.starts_with("import "))
            .count(),
        2
    );
}
#[test]
fn foreign_and_unbound_symbols_are_not_imported_by_spelling() {
    let mut a = ModuleBuilder::new();
    let foreign = a.import("./fixture.mjs", "value", "item").unwrap();
    let b = ModuleBuilder::new();
    assert_eq!(
        b.finish(vec![Stmt::expression(Expr::local(&foreign))], vec![])
            .unwrap_err(),
        BuildError::ForeignSymbol
    );
    let mut m = ModuleBuilder::new();
    let missing = m.symbol("item").unwrap();
    let _imported = m.import("./fixture.mjs", "value", "item").unwrap();
    assert!(matches!(
        m.finish(vec![Stmt::expression(Expr::local(&missing))], vec![]),
        Err(BuildError::OutOfScope(_))
    ));
}
#[test]
fn imported_bindings_cannot_be_redeclared_rebound_or_mutated_directly() {
    for mode in 0..6 {
        let mut m = ModuleBuilder::new();
        let imported = m.import("./fixture.mjs", "value", "item").unwrap();
        let body = match mode {
            0 => vec![Stmt::assign(&imported, n(1))],
            1 => vec![Stmt::constant(&imported, n(1))],
            2 => vec![Stmt::mutable(&imported, n(1))],
            3 => {
                let f = m.symbol("f").unwrap();
                vec![Stmt::function(
                    &f,
                    vec![imported.clone()],
                    vec![Stmt::return_(Expr::local(&imported))],
                )]
            }
            4 => vec![Stmt::record_write(&imported, 0, n(1)).unwrap()],
            _ => {
                let index = m.numeric_index("index").unwrap();
                vec![
                    Stmt::checked_index(&index, n(0), 1),
                    Stmt::indexed_write(&imported, &index, n(1)),
                ]
            }
        };
        let error = m.finish(body, vec![]).unwrap_err();
        if matches!(mode, 0 | 4 | 5) {
            assert!(matches!(error, BuildError::ImmutableAssignment(_)));
        } else {
            assert!(matches!(error, BuildError::DuplicateBinding(_)));
        }
    }
}
struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        let suffix = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("oxc-named-imports-{}-{suffix}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
}
#[test]
fn actual_node_esm_imports_keyword_default_live_bindings_and_export_aliases() {
    let fixture = Fixture::new();
    let filename = "fixture-import.mjs";
    fs::write(fixture.0.join(filename),"export let count=0;export function tick(){count++;}const keyword=7;export{keyword as if};export default 9;\n").unwrap();
    let specifier = format!("./{filename}");
    let mut m = ModuleBuilder::new();
    let tick = m.import(&specifier, "tick", "item").unwrap();
    let count = m.import(&specifier, "count", "item").unwrap();
    let keyword = m.import(&specifier, "if", "item").unwrap();
    let default = m.import(&specifier, "default", "item").unwrap();
    let run = m.symbol("run").unwrap();
    let module = m
        .finish(
            vec![Stmt::function(
                &run,
                vec![],
                vec![
                    Stmt::expression(Expr::call(Expr::local(&tick), vec![])),
                    Stmt::expression(Expr::call(Expr::local(&tick), vec![])),
                    Stmt::return_(Expr::binary(
                        Binary::Add,
                        Expr::local(&count),
                        Expr::binary(Binary::Add, Expr::local(&keyword), Expr::local(&default)),
                    )),
                ],
            )],
            vec![
                ("run".into(), run),
                ("count".into(), count),
                ("first".into(), tick.clone()),
                ("second".into(), tick),
            ],
        )
        .unwrap();
    assert!(module.scopes().unresolved.is_empty());
    let generated = fixture.0.join("generated.mjs");
    fs::write(&generated, module.source()).unwrap();
    let checks = "import assert from'node:assert/strict';import{pathToFileURL}from'node:url';const m=await import(pathToFileURL(process.argv[1]));assert.equal(m.first,m.second);assert.equal(m.count,0);assert.equal(m.run(),18);assert.equal(m.count,2);assert.equal(m.run(),20);assert.equal(m.count,4);console.log('NAMED IMPORT ESM PASS');";
    let result = Command::new("node")
        .args(["--input-type=module", "-e", checks])
        .arg(&generated)
        .output()
        .unwrap();
    fs::write(fixture.0.join("node.stdout"), &result.stdout).unwrap();
    fs::write(fixture.0.join("node.stderr"), &result.stderr).unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert_eq!(result.stdout, b"NAMED IMPORT ESM PASS\n");
    assert!(
        result.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
}
