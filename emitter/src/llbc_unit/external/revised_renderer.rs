//! Source-checked, fallible renderer for a delegated live apply site.
#![cfg_attr(not(test), allow(dead_code))] // Linked by the enclosing live apply assembler.
use super::{
    CallSignature, RecordContext, Result,
    event_source::{Graph, body, direct_calls},
    render::{self, Source, Target, Witness},
};
use crate::{
    llbc as l,
    llbc_host_capabilities::ResolvedCapability,
    llbc_unit::LoweredLlbc,
    scalar_core::{
        owned_text::projected_mut::hash_change::apply,
        render_header::{self, checked::Consumers, row, tail},
        vectors::bounded_map::live_view,
    },
};
use core_ir as c;
mod abi;
pub(super) use abi::Abi;

fn check_graph<'s>(
    source: &'s l::Source,
    render: &'s l::Declaration,
    records: &RecordContext<'s>,
    approved: &[ResolvedCapability],
) -> Result<(Witness<'s>, Consumers)> {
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
        Witness {
            view,
            header,
            tail,
            rows,
            reconcile,
        },
        consumers,
    ))
}

/// This witness can only be built from a checked two-loan delegate. Callers
/// select its private dependencies before lowering, then append the original
/// render role after the parent layout and external ABI have been installed.
pub(in crate::llbc_unit) struct Renderer<'s> {
    original: &'s l::Source,
    receiver: l::Id,
    site: apply::Delegated,
    source: Witness<'s>,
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
        let (spec, consumers) = check_graph(source, declaration, records, approved)?;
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

impl Renderer<'_> {
    pub(in crate::llbc_unit) fn declaration(&self) -> l::Id {
        self.site.renderer
    }

    /// Add the private renderer to the existing external assembly. Install
    /// the returned signature under declaration() in the caller's role map.
    pub(in crate::llbc_unit) fn append(&self, unit: &mut LoweredLlbc<'_>) -> Result<CallSignature> {
        let functions = unit.functions.len();
        let caps = unit.capabilities.len();
        let effects = unit
            .targets
            .external
            .as_ref()
            .ok_or("renderer requires an enclosing external root")?
            .capabilities
            .len();
        let result = self.assemble(unit);
        if result.is_err() {
            unit.functions.truncate(functions);
            unit.capabilities.truncate(caps);
            if let Some(abi) = unit.targets.external.as_mut() {
                abi.capabilities.truncate(effects);
            }
        }
        result
    }

    fn assemble(&self, unit: &mut LoweredLlbc<'_>) -> Result<CallSignature> {
        let records = &unit.records;
        if !records
            .result_drop_source
            .is_some_and(|source| std::ptr::eq(source, self.original))
        {
            return Err("renderer source differs from lowered unit".into());
        }
        let app = *records
            .ids
            .get(&self.receiver)
            .ok_or("renderer needs its external parent")?;
        let model = *records
            .ids
            .get(&self.source.view.roles().model)
            .ok_or("renderer needs its source model")?;
        let layout = crate::external_core::ApplyLayout {
            app,
            model,
            model_field: self.site.model_field,
            editing_field: self.site.editing_field,
        };
        let parent = records
            .layouts
            .get(app.0)
            .ok_or("missing renderer parent layout")?;
        let field = |i: usize| parent.fields.get(i).map(|f| f.ty);
        if field(layout.model_field) != Some(c::Type::Record(model))
            || field(layout.editing_field)
                != Some(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
            || unit.targets.external.is_none()
        {
            return Err("renderer requires checked external model and editing captures".into());
        }
        let contract = Abi::bind(self, unit)?;
        let s = &self.source;
        let function = render::lower_with_results(
            Source {
                view: &s.view,
                header: &s.header,
                tail: &s.tail,
                producers: &s.rows,
                reconcile: &s.reconcile,
            },
            layout.editing_type(),
            Target {
                records: &unit.records,
                calls: &unit.calls,
                functions: &mut unit.functions,
                capabilities: &mut unit.capabilities,
                abi: unit
                    .targets
                    .external
                    .as_mut()
                    .ok_or("missing external assembly")?,
            },
            Some(contract),
        )?;
        let parameters = vec![layout.model_type(), layout.editing_type()];
        let entry = &unit.functions[function.0];
        if entry.parameters != parameters || entry.result != c::Type::Unit {
            return Err("renderer role signature mismatch".into());
        }
        Ok(CallSignature {
            function,
            parameters,
            result: c::Type::Unit,
        })
    }
}
#[cfg(test)]
mod fixture;
#[cfg(test)]
mod revised_todo_renderer;
