//! A single argument, a literal and checked arithmetic. Charon sometimes
//! materializes two scalar copies. Only these exact dataflow edges may be
//! ignored when comparing a closed scalar companion to its pure definition.
use core_ir::{Arithmetic, Function, Operation, Overflow, Terminator, Type, UInt, Value};
const WORD: Type = Type::UInt(UInt::U32);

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
