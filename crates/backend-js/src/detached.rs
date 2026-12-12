//! Decode only compiler-staged rows. A late observation is not a checked
//! Core value, even when its receiver passed the public entry guard.
//! Validation starts after the original observation schedule has ended.
use crate::LoweringError;
use core_ir::{EnumLayout, RecordId, RecordLayout, Type, UInt, VectorElement};
use js_tooling::{Binary, Expr, ModuleBuilder, Stmt, Symbol};

pub(crate) fn scalar(
    body: &mut Vec<Stmt>,
    input: &Symbol,
    ty: Type,
) -> Result<Expr, LoweringError> {
    body.push(match ty {
        Type::UInt(UInt::U32) => Stmt::check_u32(input),
        Type::Bool => Stmt::check_bool(input),
        Type::String => Stmt::check_borrowed_text(input),
        _ => return Err(LoweringError::UnsupportedSignature),
    });
    Ok(Expr::local(input))
}

pub(crate) fn own<'a>(
    m: &mut ModuleBuilder,
    body: &mut Vec<Stmt>,
    records: &[RecordLayout],
    enums: &[EnumLayout],
    record: RecordId,
    values: impl Iterator<Item = &'a Symbol>,
) -> Result<Expr, LoweringError> {
    let mut output = vec![];
    for (field, input) in records[record.0].fields.iter().zip(values) {
        if let Type::Enum(id) = field.ty {
            let checks = enums[id.0]
                .discriminants
                .iter()
                .map(|tag| {
                    Expr::number(u64::from(*tag))
                        .map(|n| Expr::binary(Binary::Equal, Expr::local(input), n))
                })
                .collect::<Result<Vec<_>, _>>()?;
            body.push(Stmt::check_rust_value(
                checks
                    .into_iter()
                    .reduce(Expr::logical_or)
                    .ok_or(LoweringError::UnsupportedSignature)?,
            ));
            output.push(Expr::local(input));
            continue;
        }
        let Type::Vector(VectorElement::Record(element)) = field.ty else {
            output.push(scalar(body, input, field.ty)?);
            continue;
        };
        let owned = m.symbol("ownedRows")?;
        let index = m.numeric_index("cursor")?;
        let row = m.symbol("stagedRow")?;
        let mut step = vec![Stmt::constant(&row, Expr::indexed_read(input, &index))];
        let mut fields = vec![];
        for f in &records[element.0].fields {
            let slot = m.symbol("field")?;
            let key = m.admit_schema_field(&f.name);
            step.push(Stmt::constant(&slot, Expr::schema_field_read(&row, &key)));
            fields.push(scalar(&mut step, &slot, f.ty)?);
        }
        step.push(Stmt::indexed_write(&owned, &index, Expr::record(fields)));
        body.push(Stmt::constant(&owned, Expr::record(vec![])));
        body.push(Stmt::for_each_index(input, &index, step));
        output.push(Expr::local(&owned));
    }
    Ok(Expr::record(output))
}
