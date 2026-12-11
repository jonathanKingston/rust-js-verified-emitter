//! Bind the apply source window to the authorized fresh-record write checker.
#![allow(dead_code)] // External apply admission consumes this separate source witness.
use super::{ResolvedCapability, Result, fresh_record, l};
use crate::scalar_core::{RecordContext, owned_text::projected_mut::hash_change::apply};
#[cfg(test)]
pub(crate) use apply::Projection;
pub(crate) use apply::Sites;

pub(crate) fn check(
    source: &l::Source,
    caller: l::Id,
    renderer: l::Id,
    approved: &ResolvedCapability,
    records: &RecordContext<'_>,
) -> Result<Sites> {
    apply::bind(source, caller, renderer, records, |decl, write| {
        fresh_record::check(source, decl, write, approved, records)
    })
}

#[cfg(test)]
mod tests;
