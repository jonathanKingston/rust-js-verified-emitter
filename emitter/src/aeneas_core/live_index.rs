//! Translate a closed, typed Aeneas index into the existing live word
//! schedule. No LLBC function body or private result envelope is accepted
//! as the implementation. Source artifacts bind the target and input bytes.
use super::*;
use core_ir::word_vectors::{Action, Element as Item, Offset};
use serde_json::json;

const READ: &str = "expected a closed live vector read with a checked u32 selector";

fn schedule(decl: &Declaration) -> Result<(Item, Action)> {
    let [
        Scalar::Vector {
            vector: Element::Named(element),
        },
        Scalar::Named(Primitive::U32),
    ] = decl.parameters.as_slice()
    else {
        return Err(READ.into());
    };
    let (item, tag) = match (element, decl.result) {
        (ElementPrimitive::U32, Scalar::Named(Primitive::U32)) => (Item::U32, "u32"),
        (ElementPrimitive::Bool, Scalar::Named(Primitive::Bool)) => (Item::Bool, "bool"),
        _ => return Err(READ.into()),
    };

    // The selector alone may fail before length. Check both its exact
    // operand and its single use in the widening cast.
    let (action, tail, operand, slot) = match parts(&decl.body)? {
        ("bind", [ty, offset, next]) if ty == "u32" => {
            let (operation, [arg, constant]) = parts(offset)? else {
                return Err(READ.into());
            };
            if *arg != json!(["param", 1]) {
                return Err(READ.into());
            }
            let ("literal", [k]) = parts(constant)? else {
                return Err(READ.into());
            };
            let k = k.as_u64().and_then(|n| u32::try_from(n).ok()).ok_or(READ)?;
            let offset = match operation {
                "add" => Offset::Add(k),
                "sub" => Offset::Sub(k),
                _ => return Err(READ.into()),
            };
            (Action::ReadOffset(offset), next, json!(["local", 0]), 1)
        }
        _ => (Action::ReadArgument, &decl.body, json!(["param", 1]), 0),
    };
    if *tail
        != json!([
            "bind",
            "usize",
            ["ret", ["cast", "usize", operand]],
            ["vector_index", tag, ["param", 0], ["local", slot]]
        ])
    {
        return Err(READ.into());
    }
    Ok((item, action))
}

pub(crate) fn lower(
    input: &[u8],
    roots: &[String],
    source: Option<&SourceArtifacts>,
) -> Result<Vec<(Item, Action)>> {
    // Preserve the exact document for the existing strict deserializer.
    // In particular, never parse a private envelope and relabel it.
    let inner = input
        .strip_prefix(br#"{"live_aeneas_index":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(READ)?;
    let doc = document(inner)?;
    if doc.source_target.is_none()
        || roots.is_empty()
        || roots.len() > 256
        || !doc.records.is_empty()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(READ.into());
    }
    let profile = source_profile(inner, source)?;
    let actions = doc.functions.iter().map(schedule).collect::<Result<_>>()?;
    // Validate the functional operations independently of rebuilding the
    // live effect schedule. The latter is validated by word_vectors::Entry.
    for function in lower_unit(inner, roots)? {
        function
            .validate(profile)
            .map_err(|e| format!("functional vector read: {e}"))?;
    }
    Ok(actions)
}
#[cfg(test)]
mod tests {
    use super::*;

    fn declaration(body: Value) -> Declaration {
        serde_json::from_value(json!({
            "name": "Sample.load",
            "parameters": [{"vector": "u32"}, "u32"],
            "result": "u32",
            "body": body
        }))
        .unwrap()
    }

    fn read(operand: Value, slot: u32) -> Value {
        json!([
            "bind",
            "usize",
            ["ret", ["cast", "usize", operand]],
            ["vector_index", "u32", ["param", 0], ["local", slot]]
        ])
    }

    #[test]
    fn direct_or_checked_offset_must_dominate_the_only_read() {
        let i = json!(["param", 1]);
        let local = json!(["local", 0]);
        assert_eq!(
            schedule(&declaration(read(i.clone(), 0))).unwrap(),
            (Item::U32, Action::ReadArgument)
        );
        for (op, offset) in [
            ("add", Offset::Add(u32::MAX)),
            ("sub", Offset::Sub(u32::MAX)),
        ] {
            let selector = json!([op, i, ["literal", u32::MAX]]);
            let body = |tail: Value| declaration(json!(["bind", "u32", selector, tail]));
            assert_eq!(
                schedule(&body(read(local.clone(), 1))).unwrap(),
                (Item::U32, Action::ReadOffset(offset))
            );
            for tail in [
                read(i.clone(), 1),
                read(local.clone(), 0),
                read(json!(["local", 1]), 1),
            ] {
                assert!(schedule(&body(tail)).is_err());
            }
        }
    }

    #[test]
    fn reject_non_words_and_other_selector_operations() {
        for literal in [
            json!(-1),
            json!(1u64 << 32),
            json!(1.0),
            json!("1"),
            json!(null),
        ] {
            let bad = declaration(json!([
                "bind",
                "u32",
                ["add", ["param", 1], ["literal", literal]],
                read(json!(["local", 0]), 1)
            ]));
            assert!(schedule(&bad).is_err());
        }
        for op in ["mul", "call", "wrapping_add"] {
            let bad = declaration(json!([
                "bind",
                "u32",
                [op, ["param", 1], ["literal", 1]],
                read(json!(["local", 0]), 1)
            ]));
            assert!(schedule(&bad).is_err());
        }
    }
}
