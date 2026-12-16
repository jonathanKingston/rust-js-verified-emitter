//! Direct bitwise expressions use the existing 32-bit Core operations.
//! No target width, external storage, hosts or auxiliary declarations.
use super::*;

const SHAPE: &str = "expected direct bitwise operations on i32 or u32 parameters";
const U32: c::Type = c::Type::UInt(c::UInt::U32);

fn direct(f: &Declaration) -> Result<()> {
    let ("ret", [expr]) = parts(&f.body)? else {
        return Err(SHAPE.into());
    };
    let arity = match parts(expr)? {
        ("bit_not", [a]) if *a == serde_json::json!(["param", 0]) => 1,
        ("bit_and" | "bit_or" | "bit_xor", [a, b])
            if *a == serde_json::json!(["param", 0]) && *b == serde_json::json!(["param", 1]) =>
        {
            2
        }
        _ => return Err(SHAPE.into()),
    };
    if !matches!(f.result, Scalar::Named(Primitive::U32 | Primitive::I32))
        || f.parameters.len() != arity
        || f.parameters.iter().any(|ty| ty.core() != f.result.core())
    {
        return Err(SHAPE.into());
    }
    Ok(())
}

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = signed_signature::direct(input, roots, SHAPE)?;
    for f in &doc.functions {
        direct(f)?;
    }
    lower_scalar_document(doc, roots, Features::WordBits)
}

impl Lower<'_> {
    pub(super) fn word_bits(
        &mut self,
        tag: &str,
        args: &[Value],
        frame: &[(c::ValueId, c::Type)],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let (op, a, b) = match (tag, args) {
            ("bit_and", [a, b]) => (c::WordOp::And, a, Some(b)),
            ("bit_or", [a, b]) => (c::WordOp::Or, a, Some(b)),
            ("bit_xor", [a, b]) => (c::WordOp::Xor, a, Some(b)),
            ("bit_not", [a]) => (c::WordOp::Xor, a, None),
            _ => return Err(SHAPE.into()),
        };
        let (left, ty) = self.expression(a, frame, out)?;
        let right = if let Some(b) = b {
            let (right, other) = self.expression(b, frame, out)?;
            if other != ty {
                return Err(SHAPE.into());
            }
            right
        } else {
            // Complement is XOR with all ones at the original operand width.
            let mask = match ty {
                c::Type::I32 => c::Value::I32(-1),
                U32 => c::Value::UInt {
                    ty: c::UInt::U32,
                    value: u64::from(u32::MAX),
                },
                _ => return Err(SHAPE.into()),
            };
            self.push(out, c::Operation::Literal(mask))
        };
        let operation = match ty {
            c::Type::I32 => c::Operation::Numeric(c::Numeric::SignedWord { op, left, right }),
            U32 => c::Operation::Word32 { op, left, right },
            _ => return Err(SHAPE.into()),
        };
        Ok((self.push(out, operation), ty))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn direct_bits_preserve_operand_order_width_and_root_scope() {
        let roots = ["Test.bits".to_string()];
        for ty in ["u32", "i32"] {
            for op in ["bit_and", "bit_or", "bit_xor", "bit_not"] {
                let (parameters, expr) = if op == "bit_not" {
                    (json!([ty]), json!([op, ["param", 0]]))
                } else {
                    (json!([ty, ty]), json!([op, ["param", 0], ["param", 1]]))
                };
                let raw = json!({"version":1,"functions":[{"name":"Test.bits","parameters":parameters,"result":ty,"body":["ret",expr]}]});
                let bytes = serde_json::to_vec(&raw).unwrap();
                // Ordinary and cast-only paths must refuse even a fully unsigned document.
                assert!(super::super::lower_program(&bytes, &roots).is_err());
                assert!(super::super::lower_signed_casts(&bytes, &roots).is_err());
                for target in [json!(null), json!(64)] {
                    let mut annotated = raw.clone();
                    annotated["source_target"] = target;
                    assert!(lower(&serde_json::to_vec(&annotated).unwrap(), &roots).is_err());
                }
                let program = lower(&bytes, &roots).unwrap();
                assert_eq!(program.functions.len(), 1);
                program
                    .functions
                    .into_iter()
                    .next()
                    .unwrap()
                    .validate(c::PointerWidth::Bits64)
                    .unwrap();
                assert!(lower(&bytes, &["Test.other".into()]).is_err());
                for (path, change) in [
                    ("/parameters/0", json!("u8")),
                    ("/result", json!("bool")),
                    ("/body/1/0", json!("not")),
                    ("/body/1/1", json!(["param", 1])),
                    ("/body/1/1", json!(["literal", 1])),
                ] {
                    let mut bad = raw.clone();
                    *bad["functions"][0].pointer_mut(path).unwrap() = change;
                    assert!(
                        lower(&serde_json::to_vec(&bad).unwrap(), &roots).is_err(),
                        "{path}"
                    );
                }
            }
        }
    }
}
