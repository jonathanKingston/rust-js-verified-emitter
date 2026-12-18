//! Direct signed casts carry no pointer, heap, or host authority.
use super::*;

const SHAPE: &str = "expected a direct signed i32 to u32 cast";

pub(crate) fn lower(input: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = signed_signature::read(input)?;
    let raw: Value = serde_json::from_slice(input).map_err(|_| SHAPE)?;
    if roots.is_empty()
        || roots.len() > 256
        || raw.get("source_target").is_some()
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|f| &f.name).ne(roots)
        || doc.functions.iter().any(|f| {
            !matches!(f.parameters.as_slice(), [Scalar::Named(Primitive::I32)])
                || !matches!(f.result, Scalar::Named(Primitive::U32))
                || f.body != serde_json::json!(["ret", ["cast", "u32", ["param", 0]]])
        })
    {
        return Err(SHAPE.into());
    }
    lower_scalar_document(doc, roots, Features::SignedCasts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn signed_cast_requires_the_exact_input_and_output_types_and_operation() {
        let raw = json!({"version":1,"functions":[{"name":"M.change","parameters":["i32"],
            "result":"u32","body":["ret",["cast","u32",["param",0]]]}]});
        let roots = ["M.change".to_string()];
        let bytes = serde_json::to_vec(&raw).unwrap();
        assert!(document(&bytes).is_err());
        let program = lower(&bytes, &roots).unwrap();
        assert_eq!(program.functions.len(), 1);
        program
            .functions
            .into_iter()
            .next()
            .unwrap()
            .validate(c::PointerWidth::Bits64)
            .unwrap();
        assert!(lower(&bytes, &["M.other".to_string()]).is_err());
        for (path, change) in [
            ("/parameters/0", json!("u32")),
            ("/parameters/0", json!({"vector":"i32"})),
            ("/result", json!("i32")),
            ("/body/1/1", json!("u8")),
            ("/body/1/2/1", json!(1)),
            ("/body/1/2", json!(["literal", 0])),
        ] {
            let mut changed = raw.clone();
            *changed["functions"][0].pointer_mut(path).unwrap() = change;
            assert!(
                lower(&serde_json::to_vec(&changed).unwrap(), &roots).is_err(),
                "{path}"
            );
        }
    }
}
