//! Bind live helpers from original named forwarding edges. A target is
//! selected by its checked calls, never by function name or event spelling.
use super::*;
use crate::scalar_core::owned_text::projected_mut::hash_change::apply;
use crate::{
    external_core::Effects,
    llbc_unit::{LoweredLlbc, external::model_append},
    scalar_core::{
        CallSignature,
        vectors::external_remove::fixed::registration::{Constructor, Handler},
    },
};
use core_ir as c;
use std::collections::BTreeMap;

use crate::scalar_core::vectors::bounded_map::live_snapshot;

pub(in crate::llbc_unit) struct Registered<'s> {
    snapshot: live_snapshot::LiveSnapshot<'s>,
    helpers: Helpers,
    pub(in crate::llbc_unit::external) submit: submit::Checked,
    observer: apply::Delegated,
    pub(in crate::llbc_unit) hosts: BTreeSet<l::Id>,
}

impl<'s> Registered<'s> {
    pub(in crate::llbc_unit) fn check(
        source: &'s l::Source,
        plan: &Constructor,
        records: &RecordContext<'_>,
        approved: &[ResolvedCapability],
    ) -> Result<Self> {
        let graph = Graph::new(source)?;
        let mut candidates = BTreeMap::new();
        for site in &plan.registrations {
            let Handler::Forward { callee, flag: None } = site.body else {
                continue;
            };
            let d = graph.get(callee)?;
            let calls = calls(d)?;
            if matches!(calls.as_slice(),[_,lookup,_,_,_,_,observe]
                if *lookup==plan.initial.lookup && *observe==plan.initial.observe)
            {
                candidates.insert((callee, site.event), (d, calls));
            }
        }
        let ((_, event), (d, ids)) = unique(candidates.into_iter())?;
        let [prevent, required, read, _, append, clear, observe] = values(&ids)?;
        let [selector, _] = values(&selectors(d, records)?)?;
        let checked = submit::Checked::verify(
            source,
            records,
            crate::scalar_core::owned_text::projected_mut::submit::Authority {
                callee: d,
                app: plan.state,
                event,
                model_field: 0,
                prevent: graph.get(prevent)?,
                required: graph.get(required)?,
                read_value: graph.get(read)?,
                model_update: graph.get(append)?,
                clear: graph.get(clear)?,
                apply: graph.get(observe)?,
                selector,
            },
        )?;
        let mut hosts = BTreeSet::new();
        for (call, symbol) in [
            (&checked.source.prevent, "dom_prevent_default"),
            (&checked.source.value, "dom_value"),
            (&checked.source.clear, "dom_set_value"),
        ] {
            let id = host(approved, symbol)?.declaration;
            if call.host != Some(id) || !hosts.insert(id) {
                return Err(GRAPH.into());
            }
        }
        let observer = apply::delegated(source, observe, plan.state)?;
        if observer.model_field != checked.source.reservation.field || observer.editing_field != 1 {
            return Err(GRAPH.into());
        }
        let [_, producer, _, _, _, _] = values(&calls(graph.get(observer.save)?)?)?;
        let snapshot = live_snapshot::certify(source, graph.get(producer)?)?;
        let finish = unique(
            plan.registrations
                .iter()
                .filter_map(|site| match site.body {
                    Handler::Forward {
                        callee,
                        flag: Some(_),
                    } if site.event == event => Some(callee),
                    _ => None,
                }),
        )?;
        let [target_id, closest, _, _, _, last] = values(&calls(graph.get(finish)?)?)?;
        let [receiver, id] = values(&calls(graph.get(target_id)?)?)?;
        let selected = readonly_host_leaf::lookup::checked(source, graph.get(closest)?, records)?;
        let number = leaf(source, graph.get(id)?, approved, "dom_get_id", records)?;
        if last != observe
            || receiver != closest
            || selected.receiver != event
            || selected.element != number.receiver
            || selected.host != host(approved, "dom_closest")?.declaration
            || number.result != readonly_host_leaf::Output::ScalarU32
        {
            return Err(GRAPH.into());
        }
        let mut presence = Vec::new();
        for site in &plan.registrations {
            if let Handler::Forward { callee, flag: None } = site.body
                && site.event == event
                && let [candidate, target, observer] = calls(graph.get(callee)?)?.as_slice()
                && *target == target_id
                && *observer == observe
                && calls(graph.get(*candidate)?)? == [closest]
            {
                presence.push(*candidate);
            }
        }
        let matches = unique(presence.into_iter())?;
        Ok(Self {
            helpers: Helpers {
                closest,
                matches,
                target_id,
                id,
            },
            snapshot,
            observer,
            submit: checked,
            hosts,
        })
    }

    pub(in crate::llbc_unit) fn callees(&self) -> [l::Id; 4] {
        [
            self.writer(),
            self.helpers.closest,
            self.helpers.matches,
            self.helpers.target_id,
        ]
    }

    fn writer(&self) -> l::Id {
        self.observer.save
    }

    pub(in crate::llbc_unit) fn append(
        &self,
        model: c::RecordId,
        roles: &mut BTreeMap<l::Id, CallSignature>,
        unit: &mut LoweredLlbc<'_>,
    ) -> Result<()> {
        let writer =
            crate::llbc_unit::external::writer::append(self.writer(), model, &self.snapshot, unit)?;
        if roles.insert(self.writer(), writer).is_some() {
            return Err(GRAPH.into());
        }
        let source = &self.submit.source;
        let Some(c::Type::Vector(c::VectorElement::Record(row))) = unit.records.layouts[model.0]
            .fields
            .get(source.append.vector_field)
            .map(|f| f.ty)
        else {
            return Err(GRAPH.into());
        };
        let required = unit.calls.get(&source.required.function).ok_or(GRAPH)?;
        let apply = roles.get(&source.apply.function).ok_or_else(|| {
            format!(
                "live observer {} needs checked renderer {} after live storage composition",
                source.apply.function, self.observer.renderer
            )
        })?;
        let abi = unit.targets.external.as_mut().ok_or(GRAPH)?;
        let add = c::FunctionId(unit.functions.len());
        unit.functions.push(model_append::lower(
            &source.append,
            model,
            row,
            &mut Effects {
                function: add,
                capabilities: &mut unit.capabilities,
                abi,
            },
        ));
        let callees = BTreeMap::from([
            (source.append_callee, add),
            (source.required.function, required.function),
            (source.apply.function, apply.function),
        ]);
        if callees.len() != 3 {
            return Err(GRAPH.into());
        }
        let ordinary = unit
            .records
            .host_signatures
            .iter()
            .map(|(&id, h)| (id, h.capability))
            .collect();
        let function = c::FunctionId(unit.functions.len());
        let body = submit::lower(
            &self.submit,
            &unit.records.ids,
            &ordinary,
            &callees,
            &mut Effects {
                function,
                capabilities: &mut unit.capabilities,
                abi,
            },
        )?;
        let signature = CallSignature {
            function,
            parameters: body.parameters.clone(),
            result: body.result,
        };
        if roles.insert(source.declaration, signature).is_some() {
            return Err(GRAPH.into());
        }
        unit.functions.push(body);
        Ok(())
    }
}
