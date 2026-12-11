//! Source-only inventory for a conditional traversal of a live external record.
//! The distinct input observations do not grant dense provenance or a bound.
#![allow(dead_code)] // Used when the external renderer enrolls source witnesses.

use super::{
    Result, SHAPE, Site, array,
    conditional_map::{Conditional, SelectorAction},
    l,
    observations::{checked_conditional_source, is_original_declaration, source_authorities},
};
use crate::scalar_core::readonly_host_leaf;
use serde_json::Value;

pub(crate) struct LiveView<'source> {
    declaration: &'source l::Declaration,
    roles: Conditional,
}

impl<'source> LiveView<'source> {
    pub(crate) fn declaration(&self) -> &'source l::Declaration {
        self.declaration
    }

    pub(crate) fn roles(&self) -> &Conditional {
        &self.roles
    }
}

pub(crate) fn certify<'source>(
    source: &'source l::Source,
    declaration: &'source l::Declaration,
) -> Result<LiveView<'source>> {
    if !is_original_declaration(source, declaration) {
        return Err("live view requires its original unique LLBC declaration".into());
    }
    let roles = checked_conditional_source(source, declaration, &source_authorities(source)?)?;
    check_copy_provenance(source, declaration, &roles)?;
    Ok(LiveView { declaration, roles })
}

fn check_copy_provenance(
    source: &l::Source,
    declaration: &l::Declaration,
    roles: &Conditional,
) -> Result<()> {
    let root = statements(&declaration.body["Structured"]["body"])?;
    let steps = statements(&source_row(root, roles.traversal)?["kind"]["Loop"])?;
    let active =
        statements(&source_row(steps, roles.active_switch)?["kind"]["Switch"]["branches"][1])?;
    let selector = array(&source_row(steps, roles.enum_switch)?["kind"]["Switch"]["branches"])?;
    let cloned = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|candidate| candidate.def_id == roles.clone.declaration)
        .ok_or(SHAPE)?;
    let clone = statements(&cloned.body["Structured"]["body"])?;
    let u32_copy = readonly_host_leaf::copy_u32(source)?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;

    for (block, site, proof) in [
        (steps, roles.guard_copy, &u32_copy),
        (steps, roles.index_copy, &u32_copy),
        (steps, roles.completion.site, &bool_copy),
        (steps, roles.read_show, &bool_copy),
        (root, roles.read_active, &u32_copy),
        (root, roles.read_total, &u32_copy),
        (clone, roles.clone.fields[0].site, &u32_copy),
        (clone, roles.clone.fields[1].site, &bool_copy),
    ] {
        copy_operand(
            &source_row(block, site)?["kind"]["Assign"][1]["Use"][0],
            proof,
        )?;
    }
    for (block, site) in [(steps, roles.increment), (active, roles.active_increment)] {
        copy_operand(
            &source_row(block, site)?["kind"]["Assign"][1]["BinaryOp"][1],
            &u32_copy,
        )?;
    }
    for case in &roles.cases {
        let read = match case.action {
            SelectorAction::Constant(_) => continue,
            SelectorAction::ReadDone(read) | SelectorAction::NegateDone { read, .. } => read,
        };
        let arm = statements(selector.get(case.branch).ok_or(SHAPE)?)?;
        copy_operand(
            &source_row(arm, read)?["kind"]["Assign"][1]["Use"][0],
            &bool_copy,
        )?;
    }
    Ok(())
}

fn statements(block: &Value) -> Result<&[Value]> {
    array(&block["statements"])
}

fn source_row(block: &[Value], site: Site) -> Result<&Value> {
    block
        .get(site.position)
        .filter(|row| row["id"] == site.statement_id)
        .ok_or_else(|| SHAPE.into())
}

fn copy_operand(operand: &Value, proof: &Value) -> Result<()> {
    if !matches!(operand["Copy"].as_array().map(Vec::as_slice), Some([_, original]) if original == proof)
    {
        return Err("live view traversal requires exact primitive Copy provenance".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests;
