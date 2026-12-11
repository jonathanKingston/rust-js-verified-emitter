//! Private dense-record storage. Public references are not an admitted ABI.
use core_ir::{BlockId, Operation, RecordId, RecordLayout, Type, ValidatedFunction, ValueId};
use js_tooling::{BuildError, Expr, ModuleBuilder, Stmt, Symbol};
use std::collections::BTreeMap;

pub(crate) fn is_operation(op: &Operation) -> bool {
    matches!(
        op,
        Operation::RecordAllocate { .. }
            | Operation::RecordProject { .. }
            | Operation::RecordRead { .. }
            | Operation::RecordWrite { .. }
            | Operation::RecordLink { .. }
            | Operation::RecordSnapshot(_)
            | Operation::RecordShare(_)
    )
}
pub(crate) fn is_reference(ty: Type) -> bool {
    matches!(ty, Type::RecordRef { .. })
}

/// Copy each by-value occurrence; a shared source child must not become two
/// aliased mutable children. All helper declarations are hoisted together.
pub(crate) fn copy_helpers(
    m: &mut ModuleBuilder,
    records: &[RecordLayout],
    declarations: &mut Vec<Stmt>,
) -> Result<Vec<Symbol>, BuildError> {
    let copies = records
        .iter()
        .map(|_| m.symbol("recordCopy"))
        .collect::<Result<Vec<_>, _>>()?;
    for (index, layout) in records.iter().enumerate() {
        let input = m.symbol("record")?;
        let fields = layout
            .fields
            .iter()
            .enumerate()
            .map(|(field, shape)| {
                let read = Expr::record_field(Expr::local(&input), field)?;
                Ok(if let Type::Record(child) = shape.ty {
                    Expr::call(Expr::local(&copies[child.0]), vec![read])
                } else {
                    read
                })
            })
            .collect::<Result<Vec<_>, BuildError>>()?;
        declarations.push(Stmt::function(
            &copies[index],
            vec![input],
            vec![Stmt::return_(Expr::record(fields))],
        ));
    }
    Ok(copies)
}
fn record_id(function: &ValidatedFunction, block: BlockId, value: ValueId) -> RecordId {
    match function.value_type(block, value) {
        Some(Type::Record(id) | Type::RecordRef { record: id, .. }) => id,
        _ => unreachable!("validated record storage operand"),
    }
}
pub(crate) fn lower(
    op: &Operation,
    function: &ValidatedFunction,
    block: BlockId,
    values: &BTreeMap<ValueId, Symbol>,
    records: &[RecordLayout],
    copies: &[Symbol],
    body: &mut Vec<Stmt>,
) -> Result<Expr, BuildError> {
    Ok(match *op {
        Operation::RecordAllocate { value, .. } | Operation::RecordSnapshot(value) => {
            let id = record_id(function, block, value);
            Expr::call(
                Expr::local(&copies[id.0]),
                vec![Expr::local(&values[&value])],
            )
        }
        // Read-only is a static capability, not a promise that another alias
        // cannot write. Freezing or copying here would change its semantics.
        Operation::RecordShare(value) => Expr::local(&values[&value]),
        Operation::RecordProject { record, field } | Operation::RecordRead { record, field } => {
            Expr::record_field(Expr::local(&values[&record]), field)?
        }
        Operation::RecordWrite {
            record,
            field,
            value,
        } => {
            let id = record_id(function, block, record);
            let input = Expr::local(&values[&value]);
            let value = if let Type::Record(child) = records[id.0].fields[field].ty {
                Expr::call(Expr::local(&copies[child.0]), vec![input])
            } else {
                input
            };
            body.push(Stmt::record_write(&values[&record], field, value)?);
            Expr::unit()
        }
        Operation::RecordLink {
            record,
            field,
            value,
        } => {
            body.push(Stmt::record_write(
                &values[&record],
                field,
                Expr::local(&values[&value]),
            )?);
            Expr::unit()
        }
        _ => unreachable!("storage operation admitted before lowering"),
    })
}
