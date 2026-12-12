//! Link independent source witnesses by original declaration and call identity.
use super::{Result, render};
use crate::{
    llbc as l,
    llbc_host_capabilities::{self, ResolvedCapability},
    llbc_unit::LoweredLlbc,
    scalar_core::{
        RecordContext,
        dispatch_prefix::direct_arms,
        owned_text::projected_mut::hash_change,
        readonly_host_leaf,
        render_header::{self, row, tail},
        vectors::bounded_map::{live_snapshot, live_view},
    },
};
use core_ir as c;
use serde_json::Value;
use std::collections::BTreeMap;

mod aeneas_change;
pub(crate) use aeneas_change::append_change;
mod aeneas_double_click;
pub(crate) use aeneas_double_click::append_double_click;
mod aeneas_finish_keyboard;
pub(crate) use aeneas_finish_keyboard::append_finish_keyboard;
mod aeneas_submit;
pub(crate) use aeneas_submit::append_submit;
pub(super) mod arms;
mod target;

const GRAPH: &str = "external event requires its original linked source declaration graph";

pub(in crate::llbc_unit) struct Source<'s> {
    pub(super) dispatch: direct_arms::Dispatch,
    pub(super) route_tag: u32,
    pub(super) route: hash_change::Sites,
    route_declaration: l::Id,
    pub(super) apply: llbc_host_capabilities::apply::Sites,
    pub(super) apply_declaration: l::Id,
    pub(super) snapshot: live_snapshot::LiveSnapshot<'s>,
    pub(super) view: live_view::LiveView<'s>,
    pub(super) header: render_header::Header<'s>,
    pub(super) tail: tail::Tail,
    pub(super) rows: row::Producers<'s>,
    pub(super) reconcile: row::reconcile::Reconcile,
    pub(super) arms: arms::Arms,
}

impl Source<'_> {
    pub(in crate::llbc_unit) fn event_constructor(&self) -> l::Id {
        self.dispatch.prefix.constructor
    }

    pub(in crate::llbc_unit) fn parameters(
        &self,
        records: &RecordContext<'_>,
    ) -> Result<Vec<c::Type>> {
        let app = *records.ids.get(&self.dispatch.prefix.record).ok_or(GRAPH)?;
        Ok(vec![
            c::Type::External(c::ExternalType::Record {
                record: app,
                access: super::RW,
            }),
            super::U32,
            super::U32,
        ])
    }

    pub(in crate::llbc_unit) fn callees(&self) -> impl Iterator<Item = l::Id> {
        self.renderer_callees().into_iter().chain([
            self.arms.helpers.closest,
            self.arms.helpers.matches,
            self.arms.helpers.target_id,
            self.arms.helpers.id,
        ])
    }

    pub(in crate::llbc_unit) fn hosts(&self) -> impl Iterator<Item = l::Id> + '_ {
        self.renderer_hosts()
            .into_iter()
            .chain(self.arms.ordinary_hosts.iter().copied())
    }

    pub(in crate::llbc_unit) fn lower(
        &self,
        root: c::FunctionId,
        unit: &mut LoweredLlbc<'_>,
    ) -> Result<c::Function> {
        target::lower(self, root, unit)
    }

    pub(super) fn renderer_callees(&self) -> [l::Id; 8] {
        [
            self.header.required.declaration,
            self.tail.finish.declaration,
            self.rows.update.child.declaration,
            self.reconcile.item_id.site.declaration,
            self.reconcile.append.site.declaration,
            self.reconcile.insert_before.site.declaration,
            self.reconcile.skip_next.site.declaration,
            self.reconcile.remove.site.declaration,
        ]
    }

    pub(super) fn renderer_hosts(&self) -> [l::Id; 20] {
        let route = &self.route.routing;
        [
            route.producer_host,
            route.comparison_hosts[0],
            route.comparison_hosts[1],
            self.apply.write.host,
            self.header.hidden[0].host,
            self.header.hidden[1].host,
            self.header.hidden[2].host,
            self.header.toggle.host,
            self.header.number.host,
            self.header.suffix.host,
            self.header.filters.set_attribute_host,
            self.header.list.host,
            self.rows.new.create.host,
            self.rows.new.set_id.host,
            self.rows.new.set_markup.host,
            self.rows.update.class.host,
            self.rows.update.checked.host,
            self.rows.update.label_text.host,
            self.rows.update.edit_value.host,
            self.rows.update.focus.host,
        ]
    }

    pub(super) fn append_render(&self, unit: &mut LoweredLlbc<'_>) -> Result<c::FunctionId> {
        let app = *unit
            .records
            .ids
            .get(&self.dispatch.prefix.record)
            .ok_or(GRAPH)?;
        let editing = c::Type::External(c::ExternalType::OptionalU32Observation {
            record: app,
            field: self.apply.render_editing.field,
        });
        let renderer = render::append(
            render::Source {
                view: &self.view,
                header: &self.header,
                tail: &self.tail,
                producers: &self.rows,
                reconcile: &self.reconcile,
            },
            editing,
            unit,
        )?;
        super::apply::append(&self.apply, &self.snapshot, app, renderer, unit)
    }
    pub(super) fn append_route(
        &self,
        apply: c::FunctionId,
        unit: &mut LoweredLlbc<'_>,
    ) -> Result<c::FunctionId> {
        let ids = &unit.records.ids;
        let app = *ids.get(&self.dispatch.prefix.record).ok_or(GRAPH)?;
        let event = *ids.get(&self.dispatch.prefix.event_nominal).ok_or(GRAPH)?;
        let model = *ids.get(&self.view.roles().model).ok_or(GRAPH)?;
        if self.view.roles().filter_type != self.route.routing.enum_type {
            return Err(GRAPH.into());
        }
        super::route::append(&self.route, app, model, event, apply, unit)
    }
}

pub(super) struct Graph<'s>(BTreeMap<l::Id, &'s l::Declaration>);

impl<'s> Graph<'s> {
    pub(super) fn new(source: &'s l::Source) -> Result<Self> {
        let mut declarations = BTreeMap::new();
        for original in source.translated.fun_decls.iter().flatten() {
            if declarations.insert(original.def_id, original).is_some() {
                return Err(GRAPH.into());
            }
        }
        Ok(Self(declarations))
    }

    pub(super) fn get(&self, id: l::Id) -> Result<&'s l::Declaration> {
        self.0.get(&id).copied().ok_or(GRAPH.into())
    }
}

fn rows(body: &Value) -> Result<&[Value]> {
    body["statements"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or(GRAPH.into())
}

pub(super) fn direct_calls(block: &[Value]) -> Result<Vec<l::Id>> {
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

pub(super) fn body(declaration: &l::Declaration) -> Result<&[Value]> {
    rows(&declaration.body["Structured"]["body"])
}

fn last_call(block: &[Value]) -> Result<l::Id> {
    direct_calls(block)?.last().copied().ok_or(GRAPH.into())
}

pub(super) fn check_renderer<'s>(
    source: &'s l::Source,
    render_declaration: &'s l::Declaration,
    records: &RecordContext<'s>,
    approved: &[ResolvedCapability],
) -> Result<render::Witness<'s>> {
    let graph = Graph::new(source)?;
    let host = |role| {
        approved
            .iter()
            .find(|entry| entry.symbol == role)
            .map(|entry| entry.declaration)
            .ok_or(GRAPH)
    };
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
    Ok(render::Witness {
        view,
        header,
        tail,
        rows,
        reconcile,
    })
}

pub(in crate::llbc_unit) fn check<'s>(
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
    let render::Witness {
        view,
        header,
        tail,
        rows,
        reconcile,
    } = check_renderer(source, render_declaration, records, approved)?;
    let arms = arms::check(
        source,
        &dispatch,
        records,
        approved,
        apply_declaration,
        header.required.declaration,
    )?;
    Ok(Source {
        route_tag: *route_tag,
        dispatch,
        route,
        route_declaration,
        apply,
        apply_declaration,
        snapshot,
        view,
        header,
        tail,
        rows,
        reconcile,
        arms,
    })
}

/// Only the selected Change branch. The complete source checker has
/// already authenticated its capture, host read, mutation, and Apply order.
pub(crate) struct ChangeSetAllSite {
    pub(crate) app: l::Id,
    pub(crate) snapshot: l::Id,
    pub(crate) write: l::Id,
    pub(crate) render: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) key: String,
    pub(crate) caller: l::Id,
    pub(crate) dispatch: l::Id,
    pub(crate) capture: l::Id,
    pub(crate) mutation_call: l::Id,
    pub(crate) mutation: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) selector: String,
    pub(crate) closest: l::Id,
    pub(crate) closest_host: l::Id,
    pub(crate) checked_host: l::Id,
    pub(crate) helpers: [l::Id; 7],
    pub(crate) event: l::Id,
    pub(crate) element: l::Id,
    pub(crate) model: l::Id,
    pub(crate) model_field: usize,
}

pub(crate) fn check_change_set_all_site(
    source: &l::Source,
    root: l::Id,
    tag: u32,
    approved: &[ResolvedCapability],
) -> Result<ChangeSetAllSite> {
    let records = crate::llbc_unit::source_records(
        source,
        source.translated.pointer_width()?,
        approved,
        true,
    )?;
    let graph = Graph::new(source)?;
    let event = check(source, graph.get(root)?, &records, approved)?;
    let arm = &event.arms.change;
    if tag != arm.tag {
        return Err("Aeneas Set All must bind the original Change action".into());
    }
    let direct = event.dispatch.direct.get(&tag).ok_or(GRAPH)?;
    let (change, checked_host, model_field) = arm.checked.change_set_all().ok_or(GRAPH)?;
    let closest =
        readonly_host_leaf::check(source, graph.get(change.closest.call.function)?, &records)?;
    let readonly_host_leaf::Output::OptionalRecord {
        record: element,
        helper,
    } = closest.result
    else {
        return Err(GRAPH.into());
    };
    let helpers = &event.arms.helpers;
    Ok(ChangeSetAllSite {
        app: event.dispatch.prefix.record,
        snapshot: event.apply.write.producer,
        write: event.apply.write.host,
        render: event.apply.render_function,
        editing_field: event.apply.render_editing.field,
        key: event.apply.key,
        caller: arm.declaration,
        dispatch: direct.statement,
        capture: change.all.capture,
        mutation_call: change.all.mutation.site,
        mutation: change.all.mutation.function,
        apply: change.all.apply.function,
        selector: change.closest.selector.clone(),
        closest: change.closest.call.function,
        closest_host: closest.host,
        checked_host,
        helpers: [
            helpers.matches,
            helpers.target_id,
            change.checked.function,
            event.dispatch.prefix.constructor,
            helpers.closest,
            helpers.id,
            helper,
        ],
        event: event.dispatch.prefix.event_nominal,
        element,
        model: event.arms.mutations.set_all.model,
        model_field,
    })
}

pub(crate) struct LiveHashChangeSite {
    pub(crate) route: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) sites: hash_change::Sites,
}

pub(crate) fn check_hash_change_site(
    source: &l::Source,
    root: l::Id,
    tag: u32,
    approved: &[ResolvedCapability],
) -> Result<LiveHashChangeSite> {
    let records = crate::llbc_unit::source_records(
        source,
        source.translated.pointer_width()?,
        approved,
        true,
    )?;
    let graph = Graph::new(source)?;
    let original = check(source, graph.get(root)?, &records, approved)?;
    if tag != original.route_tag {
        return Err("Aeneas HashChange must bind the original inline action".into());
    }
    Ok(LiveHashChangeSite {
        route: original.route_declaration,
        apply: original.apply_declaration,
        sites: original.route,
    })
}

pub(crate) struct LinkedHashChange {
    pub(crate) app: c::RecordId,
    pub(crate) model: c::RecordId,
    pub(crate) event: c::RecordId,
    pub(crate) filter: c::EnumId,
    pub(crate) hash: c::FunctionId,
    pub(crate) compare: c::FunctionId,
    pub(crate) apply: c::FunctionId,
}

impl LiveHashChangeSite {
    pub(crate) fn lower(
        &self,
        linked: LinkedHashChange,
        effects: &mut super::Effects<'_>,
    ) -> [c::Function; 2] {
        use super::route::{self, RouteCall::Function};
        let route_id = effects.function;
        let route = route::route(
            &self.sites.routing,
            linked.model,
            linked.filter,
            [
                Function(linked.hash),
                Function(linked.compare),
                Function(linked.compare),
            ],
            effects,
        );
        effects.function = c::FunctionId(route_id.0 + 1);
        let arm = route::clear_and_route(
            &self.sites,
            linked.app,
            linked.model,
            linked.event,
            route_id,
            linked.apply,
            effects,
        );
        [route, arm]
    }
}

pub(crate) struct LiveClickSite {
    pub(crate) caller: l::Id,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) model: l::Id,
    pub(crate) matches: l::Id,
    pub(crate) target_id: l::Id,
    pub(crate) clear: l::Id,
    pub(crate) remove: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) model_field: usize,
    pub(crate) clear_selector: String,
    pub(crate) destroy_selector: String,
    checked: super::change_click::Checked,
}

pub(crate) fn check_click_site(
    source: &l::Source,
    root: l::Id,
    tag: u32,
    approved: &[ResolvedCapability],
) -> Result<LiveClickSite> {
    let records = crate::llbc_unit::source_records(
        source,
        source.translated.pointer_width()?,
        approved,
        true,
    )?;
    let graph = Graph::new(source)?;
    let original = check(source, graph.get(root)?, &records, approved)?;
    let arm = original.arms.click;
    if tag != arm.tag {
        return Err("Aeneas Click must bind the original Click action".into());
    }
    let role = arm.checked.click().ok_or(GRAPH)?;
    Ok(LiveClickSite {
        caller: arm.declaration,
        app: original.dispatch.prefix.record,
        event: original.dispatch.prefix.event_nominal,
        model: original.view.roles().model,
        matches: role.matches.call.function,
        target_id: role.destroy.target.function,
        clear: role.clear.mutation.function,
        remove: role.destroy.on_some.mutation.function,
        apply: role.clear.apply.function,
        model_field: original.apply.render_model.field,
        clear_selector: role.matches.selector.clone(),
        destroy_selector: role.destroy.selected.selector.clone(),
        checked: arm.checked,
    })
}

impl LiveClickSite {
    pub(crate) fn lower(
        &self,
        layouts: &BTreeMap<l::Id, c::RecordId>,
        callees: &BTreeMap<l::Id, c::FunctionId>,
        effects: &mut super::Effects<'_>,
    ) -> Result<c::Function> {
        super::change_click::lower(&self.checked, layouts, &BTreeMap::new(), callees, effects)
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod double_click_test;

#[cfg(test)]
mod change_set_all_test;

#[cfg(test)]
pub(super) mod replay_test;
