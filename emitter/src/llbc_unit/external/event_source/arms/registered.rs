//! Bind live helpers from original named forwarding edges. A target is
//! selected by its checked calls, never by function name or event spelling.
use super::super::target;
use super::*;
use crate::scalar_core::owned_text::projected_mut::hash_change::apply;
use crate::{
    llbc_unit::LoweredLlbc,
    scalar_core::{
        CallSignature,
        vectors::external_remove::fixed::registration::{Constructor, Handler},
    },
};
use core_ir as c;
use std::collections::BTreeMap;

use crate::scalar_core::vectors::bounded_map::live_snapshot;

pub(in crate::llbc_unit) struct Registered<'s> {
    app: l::Id,
    event: l::Id,
    snapshot: live_snapshot::LiveSnapshot<'s>,
    pub(in crate::llbc_unit::external) arms: Arms,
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
        let mut branches = Vec::new();
        let mut events = BTreeSet::new();
        for site in &plan.registrations {
            events.insert(site.event);
            let Handler::Forward { callee, flag } = site.body else {
                continue;
            };
            let declaration = graph.get(callee)?;
            // A registered target is identified by the original declaration,
            // never by a synthetic dispatch order or an event name.
            branches.push(Branch {
                tag: u32::try_from(site.target).map_err(|_| GRAPH)?,
                literal: flag,
                declaration,
                calls: calls(declaration)?,
            });
        }
        let event = unique(events.into_iter())?;
        let observer = apply::delegated(source, plan.initial.observe, plan.state)?;
        if observer.model_field != 0 || observer.editing_field != 1 {
            return Err(GRAPH.into());
        }
        let arms = check_bodies(
            source,
            records,
            approved,
            branches,
            BodyRoles {
                app: plan.state,
                event,
                model_field: observer.model_field,
                editing_field: observer.editing_field,
                apply_decl_id: plan.initial.observe,
                required_helper_id: plan.initial.lookup,
                registered: true,
            },
        )?;
        let [_, producer, _, _, _, _] = values(&calls(graph.get(observer.save)?)?)?;
        let snapshot = live_snapshot::certify(source, graph.get(producer)?)?;
        let hosts = arms.ordinary_hosts.clone();
        Ok(Self {
            app: plan.state,
            event,
            arms,
            snapshot,
            observer,
            hosts,
        })
    }

    pub(in crate::llbc_unit) fn callees(&self) -> impl Iterator<Item = l::Id> + '_ {
        [
            self.writer(),
            self.arms.helpers.closest,
            self.arms.helpers.matches,
            self.arms.helpers.target_id,
        ]
        .into_iter()
        .chain(
            self.arms
                .keyboard
                .checked
                .source()
                .narrow
                .iter()
                .map(|cast| cast.function),
        )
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
        let source = &self.arms.submit.checked.source;
        let Some(c::Type::Vector(c::VectorElement::Record(row))) = unit.records.layouts[model.0]
            .fields
            .get(source.append.vector_field)
            .map(|f| f.ty)
        else {
            return Err(GRAPH.into());
        };
        let apply = roles.get(&source.apply.function).ok_or_else(|| {
            format!(
                "live observer {} needs checked renderer {} after live storage composition",
                source.apply.function, self.observer.renderer
            )
        })?;
        let layout = target::Layout {
            app: *unit.records.ids.get(&self.app).ok_or(GRAPH)?,
            event: *unit.records.ids.get(&self.event).ok_or(GRAPH)?,
            field: self.observer.editing_field,
            model,
            row,
        };
        let ids = target::bodies(&self.arms, layout, apply.function, unit)?;
        let a = &self.arms;
        let declarations = [
            a.submit.declaration,
            a.change.declaration,
            a.click.declaration,
            a.begin.declaration,
            a.finish.declaration,
            a.keyboard.declaration,
        ];
        for (id, function) in declarations.into_iter().zip(ids) {
            let body = &unit.functions[function.0];
            let signature = CallSignature {
                function,
                parameters: body.parameters.clone(),
                result: body.result,
            };
            if roles.insert(id, signature).is_some() {
                return Err(GRAPH.into());
            }
        }
        Ok(())
    }
}
