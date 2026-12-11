//! Link independent source witnesses by original declaration and call identity.
use super::Result;
use crate::{
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    scalar_core::{
        RecordContext,
        dispatch_prefix::direct_arms,
        owned_text::projected_mut::hash_change,
        render_header::{self, row, tail},
        vectors::bounded_map::{live_snapshot, live_view},
    },
};
use serde_json::Value;
use std::collections::BTreeMap;

const GRAPH: &str = "external event requires its original linked source declaration graph";

pub(super) struct Source<'s> {
    pub(super) dispatch: direct_arms::Dispatch,
    pub(super) route_tag: u32,
    pub(super) route: hash_change::Sites,
    pub(super) apply: llbc_host_capabilities::apply::Sites,
    pub(super) apply_declaration: l::Id,
    pub(super) snapshot: live_snapshot::LiveSnapshot<'s>,
    pub(super) view: live_view::LiveView<'s>,
    pub(super) header: render_header::Header<'s>,
    pub(super) tail: tail::Tail,
    pub(super) rows: row::Producers<'s>,
    pub(super) reconcile: row::reconcile::Reconcile,
}

struct Graph<'s>(BTreeMap<l::Id, &'s l::Declaration>);

impl<'s> Graph<'s> {
    fn new(source: &'s l::Source) -> Result<Self> {
        let mut declarations = BTreeMap::new();
        for original in source.translated.fun_decls.iter().flatten() {
            if declarations.insert(original.def_id, original).is_some() {
                return Err(GRAPH.into());
            }
        }
        Ok(Self(declarations))
    }

    fn get(&self, id: l::Id) -> Result<&'s l::Declaration> {
        self.0.get(&id).copied().ok_or(GRAPH.into())
    }
}

fn rows(body: &Value) -> Result<&[Value]> {
    body["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(GRAPH.into())
}

fn direct_calls(block: &[Value]) -> Result<Vec<l::Id>> {
    block
        .iter()
        .filter_map(|row| row["kind"].get("Call"))
        .map(|call| {
            call["call"]["func"]["Regular"]["kind"]["Fun"]
                .as_u64()
                .and_then(|id| id.try_into().ok())
                .ok_or(GRAPH.into())
        })
        .collect()
}

fn body(declaration: &l::Declaration) -> Result<&[Value]> {
    rows(&declaration.body["Structured"]["body"])
}

fn last_call(block: &[Value]) -> Result<l::Id> {
    direct_calls(block)?.last().copied().ok_or(GRAPH.into())
}

pub(super) fn check<'s>(
    source: &'s l::Source,
    root: &'s l::Declaration,
    records: &RecordContext<'s>,
    approved: &[ResolvedCapability],
) -> Result<Source<'s>> {
    let graph = Graph::new(source)?;
    let dispatch = direct_arms::check(source, root)?;
    let [route_tag] = dispatch.inline.as_slice() else {
        return Err(GRAPH.into());
    };
    let inline = dispatch
        .prefix
        .arms
        .iter()
        .find(|arm| arm.tag == *route_tag)
        .ok_or(GRAPH)?;
    let switch = body(root)?
        .iter()
        .find(|site| site["id"] == dispatch.prefix.dispatch)
        .ok_or(GRAPH)?;
    let inline = rows(&switch["kind"]["Switch"]["branches"][inline.branch])?;
    let [route_declaration, apply_declaration]: [l::Id; 2] = direct_calls(inline)?
        .as_slice()
        .try_into()
        .map_err(|_| GRAPH)?;
    let setter = last_call(body(graph.get(route_declaration)?)?)?;
    let route = hash_change::check(
        source,
        root.def_id,
        *route_tag,
        hash_change::Targets {
            route: route_declaration,
            render: apply_declaration,
            setter,
        },
        records,
    )?;

    // These host roles are defined by the authorized browser ABI, not by
    // names attached to Rust functions in the selected source package.
    let authorized = |role| {
        approved
            .iter()
            .find(|entry| entry.symbol == role)
            .ok_or(GRAPH)
    };
    let host = |role| Ok::<_, String>(authorized(role)?.declaration);
    let write = authorized("dom_write_json")?;
    let render_declaration = graph.get(last_call(body(graph.get(apply_declaration)?)?)?)?;
    let apply = llbc_host_capabilities::apply::check(
        source,
        apply_declaration,
        render_declaration.def_id,
        write,
        records,
    )?;
    if apply.save_model.field != route.model_field
        || apply.render_editing.field != route.clear_field
    {
        return Err(GRAPH.into());
    }
    let snapshot = live_snapshot::certify(source, graph.get(apply.write.producer)?)?;
    let render_calls = direct_calls(body(render_declaration)?)?;
    let view = live_view::certify(source, graph.get(*render_calls.first().ok_or(GRAPH)?)?)?;
    let header_hosts = render_header::Hosts {
        query: host("dom_query")?,
        hidden: host("dom_hidden")?,
        checked: host("dom_set_checked")?,
        number_text: host("dom_number_text")?,
        text: host("dom_text")?,
        set_attribute: host("dom_attribute")?,
        first_child: host("dom_first_child")?,
    };
    let header = render_header::check(source, render_declaration, &view, records, &header_hosts)?;
    let tail = tail::check(source, render_declaration, &view, &header, records)?;
    let reconcile_declaration = graph.get(tail.reconcile.declaration)?;
    let [new, _, update]: [l::Id; 3] = direct_calls(body(reconcile_declaration)?)?
        .as_slice()
        .try_into()
        .map_err(|_| GRAPH)?;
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
    let rows = row::producers(
        source,
        [graph.get(new)?, graph.get(update)?],
        &view,
        &header,
        records,
        &hosts,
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
    Ok(Source {
        route_tag: *route_tag,
        dispatch,
        route,
        apply,
        apply_declaration,
        snapshot,
        view,
        header,
        tail,
        rows,
        reconcile,
    })
}

#[cfg(test)]
mod tests;
