//! Authenticate direct owned String moves without treating a mutable
//! reference's returned state as a public value. Both sides must have the
//! same straight-line role. Only the functional program reaches Oxc.
use super::{Intrinsics, Result, l, lower, selected_root};
use crate::compilation::{Manifest, Program, payloads::result_roots};
use core_ir::{Arithmetic, Function, Operation, Overflow, Terminator, Type, UInt, Value};
use std::collections::BTreeSet;

const BAD: &str = "expected an owned String move and matching closed scalar exports";
const WORD: Type = Type::UInt(UInt::U32);

#[derive(PartialEq)]
enum Role {
    Move,
    Offset(Arithmetic, u32),
}

fn role(body: &Function) -> Result<Role> {
    let [block] = body.blocks.as_slice() else {
        return Err(BAD.into());
    };
    let [(arg, ty)] = *block.parameters.as_slice() else {
        return Err(BAD.into());
    };
    let Terminator::Return(out) = block.terminator else {
        return Err(BAD.into());
    };
    if body.parameters != [ty] || body.result != ty {
        return Err(BAD.into());
    }
    // Charon can materialize both scalar copies. Check their dataflow
    // exactly. Never erase a copy on a String, a projection or a call.
    let (arg, instructions, out) = match block.instructions.as_slice() {
        [before, middle @ .., after] if ty == WORD && middle.len() == 2 => {
            let Operation::Copy(input) = before.operation else {
                return Err(BAD.into());
            };
            let Operation::Copy(output) = after.operation else {
                return Err(BAD.into());
            };
            if input != arg || after.result != out {
                return Err(BAD.into());
            }
            (before.result, middle, output)
        }
        other => (arg, other, out),
    };
    match (ty, instructions) {
        (Type::String, []) if arg == out => Ok(Role::Move),
        (WORD, [k, step]) if step.result == out => {
            let Operation::Literal(Value::UInt {
                ty: UInt::U32,
                value,
            }) = k.operation
            else {
                return Err(BAD.into());
            };
            let Operation::Binary {
                ty: UInt::U32,
                op: op @ (Arithmetic::Add | Arithmetic::Sub),
                overflow: Overflow::Checked,
                left,
                right,
            } = step.operation
            else {
                return Err(BAD.into());
            };
            if left != arg || right != k.result {
                return Err(BAD.into());
            }
            Ok(Role::Offset(op, u32::try_from(value).map_err(|_| BAD)?))
        }
        _ => Err(BAD.into()),
    }
}

pub(in crate::compilation) fn verify(
    source: &l::Source,
    manifest: &Manifest,
    program: &Program,
) -> Result<()> {
    let n = manifest.roots.len();
    let mut seen = BTreeSet::new();
    if manifest.exports.len() != n
        || program.functions.len() != n
        || !manifest
            .exports
            .iter()
            .all(|e| e.function < n && seen.insert(e.function))
        || source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .any(|d| d.item_meta.is_extern)
    {
        return Err(BAD.into());
    }
    let mut text = Intrinsics::identify(source)?;
    let mut moved = false;
    for (name, body) in result_roots(&manifest.roots)?
        .iter()
        .zip(&program.functions)
    {
        let declaration = selected_root(source, name)?;
        let functional = role(body)?;
        let original = match functional {
            Role::Move => {
                // The LLBC reader checks nominal String, the argument move,
                // conditional drop glue and unwind. No mutable parameter fits.
                let sig: l::Signature =
                    serde_json::from_value(declaration.signature.clone()).map_err(|_| BAD)?;
                if !matches!(sig.inputs.as_slice(), [arg] if text.is_string(arg.get()))
                    || !text.is_string(sig.output.get())
                {
                    return Err("expected an owned String input and output".into());
                }
                let checked = lower(source, declaration, &mut text, None)?;
                moved = true;
                role(&checked)?
            }
            Role::Offset(..) => role(crate::scalar_core::lower(declaration)?.ir())?,
        };
        if functional != original {
            return Err(BAD.into());
        }
    }
    if !moved {
        return Err(BAD.into());
    }
    Ok(())
}
