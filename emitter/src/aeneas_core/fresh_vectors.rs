//! A closed, linear chain of functional pushes. A Vec supplied by the caller
//! could already exceed the dense JS bound on a 64-bit source. Here the number
//! of successful pushes is the length, independent of all argument values.
use super::*;

fn scalar(ty: Scalar) -> bool {
    matches!(ty, Scalar::Named(Primitive::Bool | Primitive::U32))
}

pub(crate) fn lower(bytes: &[u8], roots: &[String]) -> Result<crate::compilation::Program> {
    let doc = document(bytes)?;
    if !doc.hosts.is_empty()
        || !doc.enums.is_empty()
        || doc.source_target.is_some()
        || doc.functions.len() != roots.len()
        || roots.is_empty()
        || doc
            .records
            .iter()
            .any(|record| record.fields.iter().any(|f| !scalar(f.ty)))
    {
        return Err("fresh vectors require closed roots and flat scalar records".into());
    }
    lower_document(
        &doc,
        roots,
        &mut host_calls::Linked::default(),
        Features::FreshVectors,
        None,
    )
    .map(|(program, _)| program)
}

fn parameter(value: &Value) -> bool {
    matches!(parts(value), Ok(("param", [index])) if index.as_u64().is_some())
}

// This is also call discovery for this closed grammar. No nested operands
// besides parameter references and flat constructors can hide a dependency.
// The ordinary expression, layout and Core checks still validate all types.
pub(super) fn check(function: &Declaration) -> Result<()> {
    let Scalar::Vector { vector } = function.result else {
        return Err("fresh vector result required".into());
    };
    if !function.parameters.iter().copied().all(scalar)
        || !matches!(
            vector,
            Element::Named(ElementPrimitive::Bool | ElementPrimitive::U32) | Element::Record { .. }
        )
    {
        return Err("unsupported fresh vector signature".into());
    }
    let element = vector.core();
    let mut cursor = &function.body;
    let mut length = 0u32;
    loop {
        let (push, next) = match parts(cursor)? {
            ("bind", [ty, step, rest]) => {
                let bound: Scalar =
                    serde_json::from_value(ty.clone()).map_err(|_| "unsupported bind type")?;
                if bound.core() != function.result.core() {
                    return Err("fresh vector bind type mismatch".into());
                }
                (step, Some(rest))
            }
            _ => (cursor, None),
        };
        let ("vector_append", [tag, base, item]) = parts(push)? else {
            return Err("expected linear fresh vector append".into());
        };
        if render_replay::parse_element(tag)? != element {
            return Err("functional vector append element type mismatch".into());
        }
        match (length.checked_sub(1), parts(base)?) {
            (None, ("vector_empty", [tag])) if render_replay::parse_element(tag)? == element => {}
            (Some(last), ("local", [index])) if index.as_u64() == Some(u64::from(last)) => {}
            _ => return Err("expected empty vector or preceding append result".into()),
        }
        let valid = match vector {
            Element::Named(_) => parameter(item),
            Element::Record { record } => matches!(parts(item)?,
                ("record", [id, fields]) if id.as_u64() == u64::try_from(record).ok()
                    && fields.as_array().is_some_and(|args| args.iter().all(parameter))),
        };
        if !valid {
            return Err(
                "fresh vector item must be a scalar parameter or flat record of parameters".into(),
            );
        }
        length = length
            .checked_add(1)
            .ok_or("fresh vector exceeds dense length limit")?;
        match next {
            Some(rest) => cursor = rest,
            None => return Ok(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::compilation::{compile, compile_fresh_aeneas};
    use serde_json::{Value, json};

    const MANIFEST: &[u8] = br#"{"roots":["other"],"exports":[{"name":"out","function":0}],"boundary":"checked_rust_scalars"}"#;

    fn document() -> Value {
        json!({"version":1, "functions":[{"name":"other","parameters":["bool","bool"],"result":{"vector":"bool"},
            "body":["bind",{"vector":"bool"},["vector_append","bool",["vector_empty","bool"],["param",1]],
                ["bind",{"vector":"bool"},["vector_append","bool",["local",0],["param",1]],
                ["vector_append","bool",["local",1],["param",0]]]]}]})
    }

    #[test]
    fn fresh_vectors_accept_only_opted_in_linear_construction() {
        use core_ir::{FunctionId, Value::Bool};
        let source = document().to_string();
        assert!(compile("aeneas", source.as_bytes(), MANIFEST).is_err());
        let unit = compile_fresh_aeneas(source.as_bytes(), MANIFEST).unwrap();
        let result = unit
            .execute(FunctionId(0), &[Bool(false), Bool(true)], 1000)
            .unwrap();
        let core_ir::Value::Vector { elements, .. } = result else {
            panic!("expected vector")
        };
        assert_eq!(elements.as_ref(), &[Bool(true), Bool(true), Bool(false)]);
    }

    #[test]
    fn fresh_vectors_reject_stale_aliases_effects_and_bad_signatures() {
        for (path, replacement) in [
            ("/body/3/3/2", json!(["local", 0])),
            ("/body/3/2/2", json!(["vector_empty", "bool"])),
            ("/body/2/2", json!(["param", 0])),
            ("/body/2/2/1", json!("u32")),
            ("/parameters/0", json!({"vector":"bool"})),
            ("/parameters/0", json!("u32")),
            ("/body/1", json!({"vector":"u32"})),
            ("/body/2/3", json!(["call", "other", []])),
            ("/body/3/2", json!(["loop", "bool", [], []])),
            ("/body/3/3/3", json!(["param", 2])),
            ("/body/3/3/3", json!(["local", 0])),
            ("/result", json!({"vector":"u8"})),
        ] {
            let mut doc = document();
            *doc["functions"][0].pointer_mut(path).unwrap() = replacement;
            assert!(
                compile_fresh_aeneas(doc.to_string().as_bytes(), MANIFEST).is_err(),
                "{doc}"
            );
        }
    }
}
