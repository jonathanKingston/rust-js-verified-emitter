//! Operand grammar and source binding for the isolated renderer replay.
use super::{Document, Element, Result, parts};
use core_ir as c;
use serde_json::Value;
use std::{cell::RefCell, collections::BTreeMap};

/// Each enrolled loop is reached only through its original empty, zero-cursor
/// initializer. The caller supplies these roles from the retained source.
pub(crate) struct AppendRole<'a> {
    pub(crate) initializer: &'a str,
    pub(crate) owner: &'a str,
    pub(crate) element: &'a str,
    pub(crate) arity: usize,
}

pub(crate) struct RenderReplay<'a> {
    pub(crate) original: &'a [u8],
    pub(crate) roots: &'a [String],
    pub(crate) roles: &'a [AppendRole<'a>],
    pub(crate) declarations: Option<&'a RefCell<BTreeMap<String, c::FunctionId>>>,
}

impl RenderReplay<'_> {
    pub(super) fn check_inputs(&self, bytes: &[u8], roots: &[String]) -> Result<()> {
        if bytes != self.original {
            return Err("functional render replay differs from its exact source IR bytes".into());
        }
        if roots != self.roots {
            return Err("functional render replay differs from its original helper roots".into());
        }
        Ok(())
    }

    pub(super) fn check_reachable(&self, doc: &Document, reachable: &[String]) -> Result<()> {
        // Check exact call sites against proven role premises. The generic
        // interpreter does not infer the loop's inductive capacity invariant.
        let roles: BTreeMap<_, _> = self.roles.iter().map(|role| (role.owner, role)).collect();
        if roles.len() != self.roles.len()
            || self.roles.iter().any(|role| {
                role.owner == role.initializer
                    || !reachable.iter().any(|name| name == role.owner)
                    || !reachable.iter().any(|name| name == role.initializer)
                    || self.roots.iter().any(|root| root == role.owner)
            })
        {
            return Err("functional render append requires its private initializer role".into());
        }
        let element_ids = doc
            .records
            .iter()
            .enumerate()
            .map(|(index, record)| {
                (
                    record.name.as_str(),
                    c::VectorElement::Record(c::RecordId(index)),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let mut append_counts = BTreeMap::<&str, usize>::new();
        let mut caller_counts = BTreeMap::<&str, usize>::new();
        for function in doc
            .functions
            .iter()
            .filter(|function| reachable.contains(&function.name))
        {
            let role = roles.get(function.name.as_str());
            inspect(&function.body, &mut |tag, args| {
                match (tag, args) {
                    ("vector_append", [element, _, _]) => {
                        let role = role
                            .ok_or("functional vector append outside its original render role")?;
                        let expected = element_ids
                            .get(role.element)
                            .ok_or("unknown render append element role")?;
                        if parse_element(element)? != *expected {
                            return Err(
                                "functional vector append differs from its nominal element role"
                                    .into(),
                            );
                        }
                        *append_counts.entry(role.owner).or_default() += 1;
                    }
                    ("call", [target, args]) => {
                        let Some(role) = target.as_str().and_then(|target| roles.get(target))
                        else {
                            return Ok(());
                        };
                        let expected = element_ids
                            .get(role.element)
                            .ok_or("unknown render append element role")?;
                        if function.name != role.initializer
                            || !starts_empty(args, *expected, role.arity)?
                        {
                            return Err("functional render loop requires its original empty initializer and zero cursor".into());
                        }
                        *caller_counts.entry(role.owner).or_default() += 1;
                    }
                    _ => {}
                }
                Ok(())
            })?;
        }
        if self.roles.iter().any(|role| {
            append_counts.get(role.owner) != Some(&1) || caller_counts.get(role.owner) != Some(&1)
        }) {
            return Err(
                "functional render loop requires exactly one append and one initializer".into(),
            );
        }
        Ok(())
    }
}

fn starts_empty(args: &Value, element: c::VectorElement, arity: usize) -> Result<bool> {
    let Some([model, vector, cursors @ ..]) = args.as_array().map(Vec::as_slice) else {
        return Ok(false);
    };
    let ("vector_empty", [declared]) = parts(vector)? else {
        return Ok(false);
    };
    Ok(cursors.len() + 2 == arity
        && !cursors.is_empty()
        && parts(model).is_ok_and(|(tag, args)| {
            tag == "param" && args.len() == 1 && args[0].as_u64() == Some(0)
        })
        && parse_element(declared)? == element
        && cursors
            .iter()
            .all(|cursor| matches!(parts(cursor), Ok(("literal", [n])) if n.as_u64() == Some(0))))
}

fn inspect(node: &Value, check: &mut impl FnMut(&str, &[Value]) -> Result<()>) -> Result<()> {
    if let Some(values) = node.as_array() {
        if let Some((Value::String(tag), args)) = values.split_first() {
            check(tag, args)?;
        }
        for item in values {
            inspect(item, check)?;
        }
    }
    Ok(())
}

pub(super) fn parse_element(value: &Value) -> Result<c::VectorElement> {
    let element: Element = serde_json::from_value(value.clone())
        .map_err(|_| "unsupported vector append element type")?;
    Ok(element.core())
}

/// Append operands are expressions over already evaluated locals. Effectful
/// producers stay explicit bind/call nodes in the functional call graph.
pub(super) fn check_operand(value: &Value, remaining: usize) -> Result<()> {
    let remaining = remaining
        .checked_sub(1)
        .ok_or("functional append operand depth exceeded")?;
    match parts(value)? {
        ("param" | "local", [index]) if index.as_u64().is_some() => Ok(()),
        ("field", [record, index, base]) if record.as_u64().is_some() && index.as_u64().is_some() => {
            check_operand(base, remaining)
        }
        ("record", [record, fields]) if record.as_u64().is_some() => {
            for field in fields.as_array().ok_or("expected functional append record fields")? {
                check_operand(field, remaining)?;
            }
            Ok(())
        }
        _ => Err("functional append operand must be an already evaluated local or owned record projection".into()),
    }
}
