//! Convert the checked browser host's public Result payload into two private
//! Core lanes. Malformed returns throw before any source edge can execute.
use core_ir::{OptionPayload, RecordLayout, ResultType, Type, UInt};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol, Typeof};

pub(crate) fn supports(layout: ResultType, records: &[RecordLayout]) -> bool {
    let Type::Record(error) = layout.payload(core_ir::ResultArm::Err) else {
        return false;
    };
    records.get(error.0).is_some_and(|record| {
        matches!(record.fields.as_slice(), [field] if field.name == "name" && field.ty == Type::String)
    }) && matches!(layout.payload(core_ir::ResultArm::Ok),
        Type::Unit | Type::Bool | Type::UInt(UInt::U32) | Type::String
        | Type::Option(OptionPayload::String))
}

fn equal(left: Expr, right: Expr) -> Expr {
    Expr::binary(Binary::Equal, left, right)
}

/// Match the single own enumerable property. Capture Object.keys exactly once
/// and read the chosen property separately, so accessor throws escape unchanged.
pub(crate) fn one_key(
    module: &mut ModuleBuilder,
    object: &Symbol,
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    body.push(Stmt::check_rust_value(Expr::logical_and(
        Expr::logical_and(
            Expr::typeof_is(Expr::local(object), Typeof::Object),
            Expr::binary(Binary::NotEqual, Expr::local(object), Expr::null()),
        ),
        Expr::logical_not(Expr::is_array(Expr::local(object))),
    )));
    let keys = module.symbol("ownKeys")?;
    let length = module.admit_schema_field("length");
    body.push(Stmt::constant(&keys, Expr::own_enumerable_keys(object)));
    body.push(Stmt::check_rust_value(equal(
        Expr::schema_field_read(&keys, &length),
        Expr::number(1)?,
    )));
    Expr::record_field(Expr::local(&keys), 0)
}

fn lane(success: bool, payload: Expr) -> Stmt {
    Stmt::return_(Expr::record(vec![Expr::boolean(success), payload]))
}

pub(crate) fn decoder(
    module: &mut ModuleBuilder,
    decode: &Symbol,
    success: Type,
) -> Result<Stmt, BuildError> {
    let result = module.symbol("result")?;
    let tag = module.symbol("resultTag")?;
    let payload = module.symbol("payload")?;
    let ok = module.admit_schema_field("ok");
    let err = module.admit_schema_field("err");
    let name = module.admit_schema_field("name");
    let mut body = vec![];
    let key = one_key(module, &result, &mut body)?;
    body.push(Stmt::constant(&tag, key));

    let mut good = vec![Stmt::constant(
        &payload,
        Expr::schema_field_read(&result, &ok),
    )];
    if success == Type::Option(OptionPayload::String) {
        good.push(Stmt::if_else(
            equal(Expr::local(&payload), Expr::null()),
            vec![lane(true, Expr::null())],
            vec![],
        ));
        let key = one_key(module, &payload, &mut good)?;
        good.push(Stmt::check_rust_value(equal(key, Expr::string("value"))));
        let field = module.admit_schema_field("value");
        let text = module.symbol("text")?;
        good.push(Stmt::constant(
            &text,
            Expr::schema_field_read(&payload, &field),
        ));
        good.push(Stmt::check_rust_value(Expr::well_formed_text(&text)));
        good.push(lane(
            true,
            Expr::object(vec![("value".into(), Expr::local(&text))])?,
        ));
    } else {
        good.push(match success {
            Type::Unit => Stmt::check_rust_value(equal(Expr::local(&payload), Expr::unit())),
            Type::Bool => Stmt::check_bool(&payload),
            Type::UInt(UInt::U32) => {
                let value = Expr::local(&payload);
                Stmt::check_rust_value(Expr::logical_and(
                    Expr::logical_and(
                        Expr::is_integer(value.clone()),
                        Expr::binary(Binary::LessEqual, Expr::number(0)?, value.clone()),
                    ),
                    Expr::binary(Binary::LessEqual, value, Expr::number(u64::from(u32::MAX))?),
                ))
            }
            Type::String => Stmt::check_rust_value(Expr::well_formed_text(&payload)),
            _ => unreachable!("checked host success payload"),
        });
        good.push(lane(true, Expr::local(&payload)));
    }
    body.push(Stmt::if_else(
        equal(Expr::local(&tag), Expr::string("ok")),
        good,
        vec![],
    ));
    body.push(Stmt::check_rust_value(equal(
        Expr::local(&tag),
        Expr::string("err"),
    )));
    let error = module.symbol("error")?;
    body.push(Stmt::constant(
        &error,
        Expr::schema_field_read(&result, &err),
    ));
    let key = one_key(module, &error, &mut body)?;
    body.push(Stmt::check_rust_value(equal(key, Expr::string("name"))));
    let text = module.symbol("errorName")?;
    body.push(Stmt::constant(
        &text,
        Expr::schema_field_read(&error, &name),
    ));
    body.push(Stmt::check_rust_value(Expr::well_formed_text(&text)));
    body.push(lane(false, Expr::record(vec![Expr::local(&text)])));
    Ok(Stmt::function(decode, vec![result], body))
}
