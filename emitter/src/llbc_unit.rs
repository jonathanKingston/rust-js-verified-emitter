//! Closed LLBC dependency discovery; the legacy single-function CLI stays separate.
use crate::{
    llbc as l,
    scalar_core::{CallSignature, direct_call, lower_raw, scan, ty},
};
use core_ir as c;
use std::collections::BTreeMap;
type Result<T> = std::result::Result<T, String>;
/// Selected roots retain their manifest indices. Reachable dependencies are
/// appended once by declaration ID, including back-edges for recursive groups.
pub fn lower_unit(source: &l::Source, roots: &[String]) -> Result<Vec<c::Function>> {
    let mut declarations = BTreeMap::new();
    for declaration in source.translated.fun_decls.iter().flatten() {
        if declarations
            .insert(declaration.def_id, declaration)
            .is_some()
        {
            return Err("duplicate LLBC function identity".into());
        }
    }
    let mut order = vec![];
    for root in roots {
        let matches: Vec<_> = declarations
            .values()
            .filter(|d| {
                d.item_meta.is_local
                    && !d.item_meta.is_extern
                    && d.src == "Normal"
                    && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(root.as_str())
            })
            .collect();
        if matches.len() != 1 {
            return Err("LLBC root must resolve uniquely".into());
        }
        order.push(matches[0].def_id);
    }
    let mut ids: BTreeMap<_, _> = order
        .iter()
        .enumerate()
        .map(|(index, id)| (*id, c::FunctionId(index)))
        .collect();
    let mut index = 0;
    while index < order.len() {
        if order.len() > 256 {
            return Err("scalar function budget exceeded".into());
        }
        let declaration = declarations
            .get(&order[index])
            .ok_or("unknown LLBC callee")?;
        if !declaration.item_meta.is_local
            || declaration.item_meta.is_extern
            || declaration.src != "Normal"
        {
            return Err("scalar Core requires local normal callees".into());
        }
        let l::Body::Structured(body) = serde_json::from_value(declaration.body.clone())
            .map_err(|e| format!("LLBC dependency body: {e}"))?
        else {
            return Err("scalar Core requires structured body".into());
        };
        scan(&body.body)?;
        fn discover(
            block: &l::Block,
            order: &mut Vec<l::Id>,
            ids: &mut BTreeMap<l::Id, c::FunctionId>,
        ) -> Result<()> {
            for statement in &block.statements {
                match &statement.kind {
                    l::StatementKind::Call(call) => {
                        let id = direct_call(call)?;
                        if let std::collections::btree_map::Entry::Vacant(entry) = ids.entry(id) {
                            entry.insert(c::FunctionId(order.len()));
                            order.push(id);
                        }
                    }
                    l::StatementKind::Switch(switch) => {
                        for branch in &switch.branches {
                            discover(branch, order, ids)?;
                        }
                    }
                    _ => {}
                }
            }
            Ok(())
        }
        discover(&body.body, &mut order, &mut ids)?;
        index += 1;
    }
    let calls = order
        .iter()
        .map(|id| {
            let declaration = declarations.get(id).ok_or("unknown LLBC callee")?;
            let signature: l::Signature =
                serde_json::from_value(declaration.signature.clone()).map_err(|e| e.to_string())?;
            Ok((
                *id,
                CallSignature {
                    function: ids[id],
                    parameters: signature
                        .inputs
                        .iter()
                        .map(|t| ty(t.get()))
                        .collect::<Result<_>>()?,
                    result: ty(signature.output.get())?,
                },
            ))
        })
        .collect::<Result<BTreeMap<_, _>>>()?;
    order
        .iter()
        .map(|id| lower_raw(declarations[id], &calls))
        .collect()
}
