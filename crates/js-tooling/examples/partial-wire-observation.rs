//! Syntax-only partial wire observation. No Core HostCapability/signature or
//! Rust source admission is created. The caller authorizes the target module.
use js_tooling::{Expr, ModuleBuilder, Stmt};
fn main() -> Result<(), Box<dyn std::error::Error>> {
    let specifier = std::env::args()
        .nth(1)
        .unwrap_or("./dom-checked.mjs".into());
    let mut module = ModuleBuilder::new();
    let read = module.import_named(&specifier, "dom_read_json", "checked_read")?;
    let observe = module.symbol("observe_wire")?;
    let from_storage = module.symbol("observe_storage")?;
    let wire = module.symbol("wire")?;
    let payload = module.symbol("payload")?;
    let key = module.symbol("key")?;
    // These exact labels are caller-admitted schema data, not type certificates.
    let value_field = module.admit_schema_field("value");
    let version_field = module.admit_schema_field("version");
    let output = module.finish(
        vec![
            Stmt::function(
                &observe,
                vec![wire.clone()],
                vec![
                    Stmt::if_else(
                        Expr::is_null(&wire),
                        vec![Stmt::return_(Expr::null())],
                        vec![],
                    ),
                    Stmt::constant(&payload, Expr::schema_field_read(&wire, &value_field)),
                    Stmt::return_(Expr::record(vec![
                        Expr::local(&payload),
                        Expr::schema_field_read(&payload, &version_field),
                    ])),
                ],
            ),
            Stmt::function(
                &from_storage,
                vec![key.clone()],
                vec![Stmt::return_(Expr::call(
                    Expr::local(&observe),
                    vec![Expr::call(Expr::local(&read), vec![Expr::local(&key)])],
                ))],
            ),
        ],
        vec![
            ("observeWire".into(), observe),
            ("observeStorage".into(), from_storage),
        ],
    )?;
    print!("{}", output.source());
    Ok(())
}
