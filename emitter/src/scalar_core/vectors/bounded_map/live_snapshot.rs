//! Source-only snapshot inventory for a live, readonly external parent.
//! Each observation requires a separate target effect. No dense input,
//! stable length, late field shape or bounded output is established here.
#![allow(dead_code)] // Consumed only after external snapshot effects are integrated.

use super::{
    Result, Witness, array, l,
    observations::{checked_traversal_source, is_original_declaration, source_authorities},
};
use crate::scalar_core::readonly_host_leaf;
use serde_json::Value;
#[cfg(test)]
use std::ptr;

pub(crate) struct LiveSnapshot<'source> {
    declaration: &'source l::Declaration,
    roles: Witness,
}

impl<'source> LiveSnapshot<'source> {
    pub(crate) fn declaration(&self) -> &'source l::Declaration {
        self.declaration
    }

    pub(crate) fn roles(&self) -> &Witness {
        &self.roles
    }
}

pub(crate) fn certify<'source>(
    source: &'source l::Source,
    declaration: &'source l::Declaration,
) -> Result<LiveSnapshot<'source>> {
    if !is_original_declaration(source, declaration) {
        return Err("live snapshot requires its original unique LLBC declaration".into());
    }
    let records = source_authorities(source)?;
    let roles = checked_traversal_source(source, declaration, &records)?;
    let original = &declaration.body["Structured"];
    let root = array(&original["body"]["statements"])?;
    let loop_ = &root[roles.traversal.position]["kind"]["Loop"];
    let steps = array(&loop_["statements"])?;
    let u32_copy = readonly_host_leaf::copy_u32(source)?;
    let bool_copy = readonly_host_leaf::copy_bool(source)?;
    let assignment_copy =
        |statement: &'source Value| &statement["kind"]["Assign"][1]["Use"][0]["Copy"];
    for (copy, expected) in [
        (
            assignment_copy(&steps[roles.guard_copy.position]),
            &u32_copy,
        ),
        (
            assignment_copy(&steps[roles.index_copy.position]),
            &u32_copy,
        ),
        (
            assignment_copy(&steps[roles.row_fields[0].site.position]),
            &u32_copy,
        ),
        (
            assignment_copy(&steps[roles.row_fields[1].site.position]),
            &bool_copy,
        ),
        (
            assignment_copy(&root[roles.next_id.site.position]),
            &u32_copy,
        ),
        (
            &steps[roles.increment.position]["kind"]["Assign"][1]["BinaryOp"][1]["Copy"],
            &u32_copy,
        ),
    ] {
        if !matches!(copy.as_array().map(Vec::as_slice), Some([_, proof]) if proof == expected) {
            return Err("live snapshot traversal requires exact primitive Copy provenance".into());
        }
    }

    Ok(LiveSnapshot { declaration, roles })
}

#[cfg(test)]
mod tests;
