//! Translate a closed, typed Aeneas index into the existing live word
//! schedule. No LLBC function body or private result envelope is accepted
//! as the implementation. Source artifacts bind the target and input bytes.
use super::*;
use core_ir::word_vectors::{Action, Element as Item, Offset};
use serde_json::json;

const READ: &str = "expected a closed live vector read with a checked u32 selector";

// As in LLBC, constant indices are below the largest possible array
// length. Computed u32 selectors retain their full range, including MAX.
fn literal_lookup(tree: &Value, tag: &str, receiver: &Value) -> Result<u32> {
    let ("vector_index", [item, base, index]) = parts(tree)? else {
        return Err(READ.into());
    };
    let ("cast", [target, operand]) = parts(index)? else {
        return Err(READ.into());
    };
    let ("literal", [k]) = parts(operand)? else {
        return Err(READ.into());
    };
    if item != tag || base != receiver || target != "usize" {
        return Err(READ.into());
    }
    k.as_u64()
        .and_then(|n| u32::try_from(n).ok())
        .filter(|&n| n < u32::MAX)
        .ok_or_else(|| READ.into())
}

fn constant_action(body: &Value, tag: &str) -> Result<Action> {
    let vector = json!(["param", 0]);
    let ("bind", [ty, first, next]) = parts(body)? else {
        return Ok(Action::Read(literal_lookup(body, tag, &vector)?));
    };
    let ("bind", [other, second, result]) = parts(next)? else {
        return Err(READ.into());
    };
    if tag != "u32" || ty != tag || other != tag {
        return Err(READ.into());
    }
    let (operation, [a, b]) = parts(result)? else {
        return Err(READ.into());
    };
    if *a != json!(["local", 0]) || *b != json!(["local", 1]) {
        return Err(READ.into());
    }
    // Even equal subscripts describe two independently fallible reads.
    Ok(Action::ReadPair {
        left: literal_lookup(first, tag, &vector)?,
        right: literal_lookup(second, tag, &vector)?,
        op: match operation {
            "add" => c::Arithmetic::Add,
            "sub" => c::Arithmetic::Sub,
            _ => return Err(READ.into()),
        },
    })
}

fn element(ty: Scalar, result: Scalar) -> Result<(Item, &'static str)> {
    let Scalar::Vector {
        vector: Element::Named(element),
    } = ty
    else {
        return Err(READ.into());
    };
    match (element, result) {
        (ElementPrimitive::I32, Scalar::Named(Primitive::I32)) => Ok((Item::I32, "i32")),
        (ElementPrimitive::U32, Scalar::Named(Primitive::U32)) => Ok((Item::U32, "u32")),
        (ElementPrimitive::Bool, Scalar::Named(Primitive::Bool)) => Ok((Item::Bool, "bool")),
        _ => Err(READ.into()),
    }
}

fn plan(decl: &Declaration, records: &[Record]) -> Result<LiveVector> {
    match decl.parameters.as_slice() {
        [Scalar::Record { record }] => {
            let [field] = records.get(*record).ok_or(READ)?.fields.as_slice() else {
                return Err(READ.into());
            };
            let (element, tag) = element(field.ty, decl.result)?;
            let receiver = json!(["field", record, 0, ["param", 0]]);
            let index = literal_lookup(&decl.body, tag, &receiver)?;
            Ok(LiveVector {
                element,
                action: Action::Read(index),
                field: Some(field.name.clone()),
            })
        }
        [ty] => {
            let (element, tag) = element(*ty, decl.result)?;
            Ok(LiveVector {
                element,
                action: constant_action(&decl.body, tag)?,
                field: None,
            })
        }
        _ => {
            let (element, action) = schedule(decl)?;
            Ok(LiveVector {
                element,
                action,
                field: None,
            })
        }
    }
}

fn schedule(decl: &Declaration) -> Result<(Item, Action)> {
    let [ty, Scalar::Named(Primitive::U32)] = decl.parameters.as_slice() else {
        return Err(READ.into());
    };
    let (item, tag) = element(*ty, decl.result)?;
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
) -> Result<Vec<LiveVector>> {
    // Preserve the exact document for the existing strict deserializer.
    // In particular, never parse a private envelope and relabel it.
    let inner = input
        .strip_prefix(br#"{"live_aeneas_index":"#)
        .and_then(|body| body.strip_suffix(b"}"))
        .ok_or(READ)?;
    let doc = signed_signature::read(inner)?;
    if doc.source_target.is_none()
        || roots.is_empty()
        || roots.len() > 256
        || doc.records.len() > roots.len()
        || !doc.enums.is_empty()
        || !doc.hosts.is_empty()
        || doc.functions.iter().map(|d| &d.name).ne(roots)
    {
        return Err(READ.into());
    }
    source_provenance::bound_source(doc.source_target.as_ref(), source)?;
    let profile = c::PointerWidth::Bits64;
    let actions = doc
        .functions
        .iter()
        .map(|decl| plan(decl, &doc.records))
        .collect::<Result<_>>()?;
    let used = doc
        .functions
        .iter()
        .filter_map(|decl| match decl.parameters.first() {
            Some(Scalar::Record { record }) => Some(*record),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    if used.len() != doc.records.len() {
        return Err(READ.into());
    }
    // Validate the original functional operations and nominal layouts before
    // constructing their independently validated live word vector schedules.
    let program = lower_scalar_document(doc, roots, Features::LiveReads)?;
    let exports = roots
        .iter()
        .enumerate()
        .map(|(id, name)| c::Export {
            name: name.clone(),
            function: c::FunctionId(id),
        })
        .collect();
    c::CompilationUnit::validate_with_records(
        program.functions,
        exports,
        c::Boundary::CheckedRustScalars,
        profile,
        program.records,
    )
    .map_err(|e| format!("functional vector read: {e}"))?;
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
    fn constant_schedule_keeps_both_observations_and_operand_order() {
        let get = |k: u32| {
            json!([
                "vector_index",
                "u32",
                ["param", 0],
                ["cast", "usize", ["literal", k]]
            ])
        };
        for k in [0, 1, u32::MAX - 1] {
            let pair = |op: &str, a: u32, b: u32| {
                json!([
                    "bind",
                    "u32",
                    get(k),
                    ["bind", "u32", get(k), [op, ["local", a], ["local", b]]]
                ])
            };
            assert_eq!(constant_action(&get(k), "u32").unwrap(), Action::Read(k));
            assert_eq!(
                constant_action(&pair("sub", 0, 1), "u32").unwrap(),
                Action::ReadPair {
                    left: k,
                    right: k,
                    op: c::Arithmetic::Sub
                }
            );
            for bad in [pair("sub", 1, 0), pair("add", 0, 0), pair("mul", 0, 1)] {
                assert!(constant_action(&bad, "u32").is_err());
            }
        }
        assert!(constant_action(&get(u32::MAX), "u32").is_err());
    }

    #[test]
    fn record_identity_and_projection_have_to_agree() {
        let layout =
            |name, key| json!({"name": name, "fields":[{"name":key,"ty":{"vector":"bool"}}]});
        let records: Vec<Record> =
            serde_json::from_value(json!([layout("A", "left"), layout("B", "right")])).unwrap();
        let read = |parent: u32, slot: u32| {
            serde_json::from_value(json!({
                "name": "Sample.get", "parameters": [{"record": 1}], "result": "bool",
                "body": ["vector_index", "bool", ["field", parent, slot, ["param", 0]],
                         ["cast", "usize", ["literal", 1]]]
            }))
            .unwrap()
        };
        let valid = plan(&read(1, 0), &records).unwrap();
        assert_eq!(valid.field.as_deref(), Some("right"));
        assert_eq!(valid.action, Action::Read(1));
        assert!(plan(&read(0, 0), &records).is_err());
        assert!(plan(&read(1, 1), &records).is_err());
        assert!(plan(&read(1, 0), &records[..1]).is_err());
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
