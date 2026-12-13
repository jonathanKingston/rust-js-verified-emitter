//! Checked optional arguments. Text inputs used only as discriminants
//! are captured once. Scalar bindings retain live projection semantics.
use super::LoweringError;
use core_ir::{
    BlockId, CompilationUnit, Operation, OptionPayload, Terminator, Type, UInt, ValidatedFunction,
};
use js_tooling::{Binary, BuildError, Expr, ModuleBuilder, Stmt, Symbol, Typeof};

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

// Live scalar options keep the caller's original object. Validation and
// each later binding of Some are distinct observations. Only shape checks
// use hasOwn. The source projection itself is an ordinary property read.
pub(super) fn scalar(payload: OptionPayload) -> bool {
    matches!(
        payload,
        OptionPayload::Bool
            | OptionPayload::I32
            | OptionPayload::F64
            | OptionPayload::UInt(UInt::U32)
    )
}

fn admits_live_input(f: &ValidatedFunction, packed: bool) -> bool {
    // Block parameters can carry a live input, including around a cycle.
    // A returned wrapper must come from a local constructor at that exit.
    // Core checks its scalar payload, block-local uses and unique SSA ids.
    // No copy of a wrapper, store, aggregate or call can export an input.
    let plain = |ty| {
        matches!(
            ty,
            Type::Bool | Type::I32 | Type::F64 | Type::UInt(UInt::U32)
        )
    };
    let ir = f.ir();
    let fresh = matches!(ir.result, Type::Option(p) if scalar(p));
    (plain(ir.result) || fresh || packed && matches!(ir.result, Type::Result(_)))
        && ir.blocks.iter().enumerate().all(|(i, b)| {
            if fresh
                && let Terminator::Return(value) = b.terminator
                && !b.instructions.iter().any(|ins| {
                    ins.result == value
                        && matches!(
                            ins.operation,
                            Operation::OptionSome(_) | Operation::OptionNone(_)
                        )
                })
            {
                return false;
            }
            b.parameters
                .iter()
                .all(|&(_, ty)| plain(ty) || matches!(ty, Type::Option(p) if scalar(p)))
                && b.instructions.iter().all(|ins| {
                    // Only the sealed packer may consume the constructed
                    // Result. Never expose the Option object through it.
                    if packed && matches!(ins.operation, Operation::Result { .. }) {
                        return matches!(b.terminator,Terminator::Return(id) if id==ins.result);
                    }
                    if matches!(
                        ins.operation,
                        Operation::OptionSome(_) | Operation::OptionNone(_)
                    ) {
                        return fresh
                            && matches!(b.terminator, Terminator::Return(id) if id == ins.result);
                    }
                    matches!(
                        ins.operation,
                        Operation::Literal(_)
                            | Operation::Copy(_)
                            | Operation::Not(_)
                            | Operation::Binary { .. }
                            | Operation::Compare { .. }
                            | Operation::Numeric(_)
                            | Operation::Word32 { .. }
                            | Operation::ScalarOptionIsSome(_)
                    ) && f.value_type(BlockId(i), ins.result).is_some_and(plain)
                })
        })
}

pub(super) fn live_checks(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    unit: &CompilationUnit,
) -> Result<Vec<(OptionPayload, Symbol)>, LoweringError> {
    let mut checks = Vec::new();
    for export in unit.exports() {
        let f = &unit.functions()[export.function.0];
        for &ty in &f.ir().parameters {
            let Type::Option(payload) = ty else { continue };
            if !scalar(payload) {
                continue;
            }
            if !unit.host_capabilities().is_empty() || !admits_live_input(f, false) {
                return Err(LoweringError::UnsupportedSignature);
            }
            if checks.iter().any(|(p, _)| *p == payload) {
                continue;
            }
            let check = payload_guard(m, decls, payload)?;
            checks.push((payload, check));
        }
    }
    Ok(checks)
}

pub(super) fn validate_live(
    m: &mut ModuleBuilder,
    input: &Symbol,
    payload: OptionPayload,
    checks: &[(OptionPayload, Symbol)],
) -> Result<Stmt, LoweringError> {
    let (_, check) = checks
        .iter()
        .find(|(p, _)| *p == payload)
        .ok_or(LoweringError::UnsupportedSignature)?;
    let reads = match payload {
        OptionPayload::Bool | OptionPayload::F64 => 1,
        OptionPayload::UInt(UInt::U32) => 3,
        OptionPayload::I32 => 4,
        _ => return Err(LoweringError::UnsupportedSignature),
    };
    let field = m.admit_schema_field("value");
    let mut body = vec![
        Stmt::check_rust_value(Expr::typeof_is(Expr::local(input), Typeof::Object)),
        Stmt::check_rust_value(Expr::logical_not(Expr::is_array(Expr::local(input)))),
        Stmt::check_rust_value(Expr::schema_path_has_own(input, &[], &field)),
    ];
    // Preserve the original sequence for valid getters. Reject invalid
    // observations independently, including alternating out-of-range words.
    for _ in 0..reads {
        body.push(Stmt::expression(Expr::call(
            Expr::local(check),
            vec![Expr::schema_field_read(input, &field)],
        )));
    }
    Ok(Stmt::if_else(
        Expr::logical_not(Expr::is_null(input)),
        body,
        vec![],
    ))
}

fn payload_guard(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    payload: OptionPayload,
) -> Result<Symbol, LoweringError> {
    let check = m.symbol("checkPayload")?;
    let value = m.symbol("payload")?;
    let read = || Expr::local(&value);
    let predicate = match payload {
        OptionPayload::Bool => Expr::typeof_is(read(), Typeof::Boolean),
        // All binary64 values, including both zeros, infinities and NaN.
        OptionPayload::F64 => Expr::typeof_is(read(), Typeof::Number),
        OptionPayload::UInt(UInt::U32) | OptionPayload::I32 => {
            let signed = payload == OptionPayload::I32;
            let (min, max) = if signed {
                (Expr::i32(i32::MIN), Expr::i32(i32::MAX))
            } else {
                (Expr::i32(0), Expr::number(u32::MAX.into())?)
            };
            let valid = Expr::logical_and(
                Expr::logical_and(
                    Expr::is_integer(read()),
                    Expr::binary(Binary::GreaterEqual, read(), min),
                ),
                Expr::binary(Binary::LessEqual, read(), max),
            );
            if signed {
                Expr::logical_and(valid, Expr::logical_not(Expr::is_negative_zero(read())))
            } else {
                valid
            }
        }
        _ => return Err(LoweringError::UnsupportedSignature),
    };
    decls.push(Stmt::function(
        &check,
        vec![value.clone()],
        vec![Stmt::check_rust_value(predicate), Stmt::return_(read())],
    ));

    Ok(check)
}

pub(super) fn packed_check(
    m: &mut ModuleBuilder,
    decls: &mut Vec<Stmt>,
    root: &core_ir::result_packing::OptionEntry,
) -> Result<(OptionPayload, Symbol), LoweringError> {
    let f = &root.core().functions()[0];
    let [Type::Option(payload), ..] = f.ir().parameters.as_slice() else {
        return Err(LoweringError::UnsupportedSignature);
    };
    if !admits_live_input(f, true) {
        return Err(LoweringError::UnsupportedSignature);
    }
    Ok((*payload, payload_guard(m, decls, *payload)?))
}
