//! Source-checked, fallible renderer for a delegated live apply site.
#![allow(dead_code)] // Linked by the enclosing live apply assembler.
use super::super::event_source::{Graph, body, direct_calls};
use super::{RecordContext, Result};
use crate::{
    llbc as l,
    llbc_host_capabilities::ResolvedCapability,
    scalar_core::{
        render_header::{self, checked::Consumers, tail},
        vectors::bounded_map::live_view,
    },
};

fn prefix<'s>(
    source: &'s l::Source,
    render: &'s l::Declaration,
    records: &RecordContext<'s>,
    approved: &[ResolvedCapability],
) -> Result<(render_header::Header<'s>, tail::Tail, Consumers)> {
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
    Ok((header, tail, consumers))
}

#[cfg(test)]
mod tests;
