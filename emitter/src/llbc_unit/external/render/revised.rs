//! Source-checked, fallible renderer for a delegated live apply site.
#![allow(dead_code)] // Linked by the enclosing live apply assembler.
use super::super::event_source::{Graph, body, direct_calls};
use super::{RecordContext, Result};
use crate::{
    llbc as l,
    llbc_host_capabilities::ResolvedCapability,
    scalar_core::{
        render_header::{self, checked::Consumers, row, tail},
        vectors::bounded_map::live_view,
    },
};

fn prefix<'s>(
    source: &'s l::Source,
    render: &'s l::Declaration,
    records: &RecordContext<'s>,
    approved: &[ResolvedCapability],
) -> Result<(super::Witness<'s>, Consumers)> {
    let graph = Graph::new(source)?;
    let host = |role: &str| {
        let mut matches = approved.iter().filter(|cap| cap.symbol == role);
        let only = matches.next().ok_or("missing renderer host")?;
        if matches.next().is_some() {
            return Err("ambiguous renderer host");
        }
        Ok(only.declaration)
    };
    let calls = |id| direct_calls(body(graph.get(id)?)?);
    let sites = direct_calls(body(render)?)?;
    let [projection, required, .., select, _, _, _] = sites.as_slice() else {
        return Err("missing renderer prefix".into());
    };
    let view = live_view::certify(source, graph.get(*projection)?)?;
    let filters = calls(*select)?;
    let links = calls(*filters.first().ok_or("missing renderer link")?)?;
    let lookups = calls(*required)?;
    let ([_, _, done, _, _], [_, found, _]) = (links.as_slice(), lookups.as_slice()) else {
        return Err("missing renderer result consumers".into());
    };
    let consumers = Consumers {
        done: *done,
        found: *found,
        scroll: host("dom_scroll_into_view_with_options")?,
    };
    let header_hosts = render_header::Hosts {
        query: host("dom_query")?,
        hidden: host("dom_hidden")?,
        checked: host("dom_set_checked")?,
        number_text: host("dom_number_text")?,
        text: host("dom_text")?,
        set_attribute: host("dom_attribute")?,
        first_child: host("dom_first_child")?,
    };
    let header = render_header::check_with_results(
        source,
        render,
        &view,
        records,
        &header_hosts,
        Some(consumers),
    )?;
    let tail = tail::check(source, render, &view, &header, records)?;
    let reconcile_declaration = graph.get(tail.reconcile.declaration)?;
    let [new, _, done, update]: [l::Id; 4] = calls(tail.reconcile.declaration)?
        .try_into()
        .map_err(|_| "unlinked row producers")?;
    if done != consumers.done {
        return Err("inconsistent row result consumer".into());
    }
    let hosts = row::Authorities {
        header: &header_hosts,
        create: host("dom_create")?,
        set_id: host("dom_id")?,
        set_markup: host("dom_html")?,
        set_value: host("dom_set_value")?,
        focus: host("dom_focus")?,
        item_id: host("dom_get_id")?,
        append: host("dom_append")?,
        insert_before: host("dom_insert_before")?,
        next: host("dom_next_sibling")?,
        remove: host("dom_remove")?,
    };
    let rows = row::with_results(
        source,
        [graph.get(new)?, graph.get(update)?],
        &view,
        &header,
        records,
        &hosts,
        Some(consumers),
    )?;
    let reconcile = row::reconcile::check(
        source,
        reconcile_declaration,
        &view,
        &header,
        &rows,
        records,
        &hosts,
    )?;

    Ok((
        super::Witness {
            view,
            header,
            tail,
            rows,
            reconcile,
        },
        consumers,
    ))
}

use crate::scalar_core::owned_text::projected_mut::hash_change::apply;

/// This witness can only be built from a checked two-loan delegate. Callers
/// select its private dependencies before lowering, then append the original
/// render role after the parent layout and external ABI have been installed.
pub(in crate::llbc_unit) struct Renderer<'s> {
    original: &'s l::Source,
    receiver: l::Id,
    site: apply::Delegated,
    source: super::Witness<'s>,
    consumers: Consumers,
}

impl<'s> Renderer<'s> {
    pub(in crate::llbc_unit) fn check(
        source: &'s l::Source,
        caller: l::Id,
        receiver: l::Id,
        records: &RecordContext<'s>,
        approved: &[ResolvedCapability],
    ) -> Result<Self> {
        let site = apply::delegated(source, caller, receiver)?;
        let declaration = Graph::new(source)?.get(site.renderer)?;
        let (spec, consumers) = prefix(source, declaration, records, approved)?;
        Ok(Self {
            original: source,
            receiver,
            site,
            source: spec,
            consumers,
        })
    }
    pub(in crate::llbc_unit) fn callees(&self) -> [l::Id; 9] {
        let s = &self.source;
        [
            s.header.required.declaration,
            s.tail.finish.declaration,
            self.consumers.done,
            self.consumers.found,
            s.reconcile.item_id.site.declaration,
            s.reconcile.append.site.declaration,
            s.reconcile.insert_before.site.declaration,
            s.reconcile.skip_next.site.declaration,
            s.reconcile.remove.site.declaration,
        ]
    }
    pub(in crate::llbc_unit) fn hosts(&self) -> [l::Id; 14] {
        let s = &self.source;
        [
            s.header.required.query_host,
            s.header.hidden[0].host,
            s.header.toggle.host,
            s.header.number.host,
            s.header.suffix.host,
            s.header.filters.set_attribute_host,
            s.header.list.host,
            s.rows.new.create.host,
            s.rows.new.set_id.host,
            s.rows.new.set_markup.host,
            s.rows.update.label_text.host,
            s.rows.update.edit_value.host,
            s.rows.update.focus.host,
            self.consumers.scroll,
        ]
    }
}

#[cfg(test)]
mod tests;
