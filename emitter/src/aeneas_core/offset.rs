//! A single argument, a literal and checked arithmetic. Charon sometimes
//! materializes two scalar copies. Only these exact dataflow edges may be
//! ignored when comparing a closed scalar companion to its pure definition.
use core_ir::{Arithmetic, Function, Operation, Overflow, Terminator, Type, UInt, Value};
const WORD: Type = Type::UInt(UInt::U32);

/// A source-bound companion must agree with the original public root
/// selected by the calling profile, including the erased Copy witness.
pub(crate) fn authenticate(
    source: &crate::llbc::Source,
    d: &crate::llbc::Declaration,
    body: &Function,
) -> Result<(), String> {
    use crate::scalar_core::{self, readonly_host_leaf};
    use serde_json::json;
    const OFFSET: &str = "Aeneas checked offset disagrees with its Rust declaration";
    let expected = role(body).ok_or(OFFSET)?;
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    if !std::ptr::eq(
        scalar_core::dispatch_prefix::nominals::function(source, d.def_id)?,
        d,
    ) || d.signature
        != json!({"is_unsafe":false,"abi":"Rust","is_variadic":false,
        "inputs":[word],"output":word})
    {
        return Err(OFFSET.into());
    }
    // The structured scalar lowering intentionally erases the raw Copy
    // dictionary. Check it against Charon before comparing dataflow.
    let copy = readonly_host_leaf::copy_u32(source)?;
    readonly_host_leaf::check_copies(&d.body, |place, witness| {
        if place["ty"] != word || witness != &copy {
            return Err(OFFSET.into());
        }
        Ok(())
    })?;
    if role(scalar_core::lower(d)?.ir()) != Some(expected) {
        return Err(OFFSET.into());
    }
    Ok(())
}

/// Decode a checked step on the selected parameter. In a standalone
/// scalar function that parameter is zero. A vector selector can use a
/// later position, so its reader must supply the index.
pub(super) fn literal(
    body: &serde_json::Value,
    parameter: usize,
) -> super::Result<Option<(Arithmetic, u32)>> {
    let (op, [a, b]) = super::parts(body)? else {
        return Ok(None);
    };
    if *a != serde_json::json!(["param", parameter]) {
        return Ok(None);
    }
    let ("literal", [n]) = super::parts(b)? else {
        return Ok(None);
    };
    let Some(k) = n.as_u64().and_then(|i| u32::try_from(i).ok()) else {
        return Ok(None);
    };
    Ok(match op {
        "add" => Some((Arithmetic::Add, k)),
        "sub" => Some((Arithmetic::Sub, k)),
        _ => None,
    })
}

pub(super) fn companion(f: &super::Declaration) -> bool {
    matches!(
        f.parameters.as_slice(),
        [super::Scalar::Named(super::Primitive::U32)]
    ) && matches!(f.result, super::Scalar::Named(super::Primitive::U32))
        && matches!(literal(&f.body, 0), Ok(Some(_)))
}

pub(crate) fn role(body: &Function) -> Option<(Arithmetic, u32)> {
    let [block] = body.blocks.as_slice() else {
        return None;
    };
    let [(arg, WORD)] = *block.parameters.as_slice() else {
        return None;
    };
    let Terminator::Return(out) = block.terminator else {
        return None;
    };
    if body.parameters != [WORD] || body.result != WORD {
        return None;
    }
    let (input, instructions, result) = match block.instructions.as_slice() {
        [before, middle @ .., after] if middle.len() == 2 => {
            let Operation::Copy(first) = before.operation else {
                return None;
            };
            let Operation::Copy(last) = after.operation else {
                return None;
            };
            if first != arg || after.result != out {
                return None;
            }
            (before.result, middle, last)
        }
        other => (arg, other, out),
    };
    let [k, step] = instructions else { return None };
    let Operation::Literal(Value::UInt {
        ty: UInt::U32,
        value,
    }) = k.operation
    else {
        return None;
    };
    let Operation::Binary {
        ty: UInt::U32,
        op: op @ (Arithmetic::Add | Arithmetic::Sub),
        overflow: Overflow::Checked,
        left,
        right,
    } = step.operation
    else {
        return None;
    };
    if left != input || right != k.result || step.result != result {
        return None;
    }
    Some((op, u32::try_from(value).ok()?))
}
