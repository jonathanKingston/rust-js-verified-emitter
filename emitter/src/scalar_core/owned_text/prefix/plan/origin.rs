//! Source-only origin for a literal strip on a local String or on one
//! String field. This identifies the place a storage plan must keep live.
//! It does not certify aliasing, partial moves, permitted uses or cleanup.
use super::*;
use crate::scalar_core::{owned_text::view, promoted_str};

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub(crate) struct Origin {
    pub owner: l::Id,
    pub field: Option<usize>,
    pub receiver: l::Id,
    pub carrier: l::Id,
    pub argument: l::Id,
    pub subject: l::Id,
}
impl Plan {
    pub(crate) fn origin(&self, call: &l::CallStatement) -> Option<Origin> {
        self.origins.get(&ptr::from_ref(call)).copied()
    }
}
impl Sites<'_, '_> {
    pub(super) fn origin(
        &self,
        block: &l::Block,
        raw: &Value,
        i: usize,
        call: &l::CallStatement,
        plan: &mut Plan,
    ) -> Result<()> {
        if !matches!(plan.method(call), Some(Method::Prefix | Method::Suffix)) || i < 7 {
            return Ok(());
        }
        let steps = &block.statements[i - 7..i];
        let l::StatementKind::Call(as_str) = &steps[2].kind else {
            return Ok(());
        };
        if !self.records.owned_text.validate_as_str_call(as_str, true)? {
            return Ok(());
        }
        let l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) = &steps[1].kind else {
            return Err(FLOW.into());
        };
        view::check_borrow(borrow, self.records)?;
        let place = &raw["statements"][i - 6]["kind"]["Assign"][1]["Ref"]["place"];
        let (owner, field) = match &borrow.place.kind {
            l::PlaceKind::Local(_) => (self.local(place)?, None),
            l::PlaceKind::Projection(base, l::Projection::Field(None, index)) => {
                let l::Type::Adt(a) = base.ty.get() else {
                    return Err(FLOW.into());
                };
                let base = &place["kind"]["Projection"][0];
                if base["ty"] != adt(a.id, None) {
                    return Err(FLOW.into());
                }
                let decl = unique(
                    self.records
                        .pattern_source
                        .ok_or(FLOW)?
                        .translated
                        .type_decls
                        .iter()
                        .flatten()
                        .filter(|d| d.def_id == a.id),
                )?;
                if !decl.item_meta.is_local
                    || decl.src != "Normal"
                    || json!(decl.generics) != parameters(json!([]))
                    || decl.kind["Struct"][*index]["ty"]
                        != adt(self.records.owned_text.string.ok_or(FLOW)?, None)
                {
                    return Err(FLOW.into());
                }
                (self.local(base)?, Some(*index))
            }
            _ => return Ok(()),
        };
        let kind = |n: usize| &raw["statements"][i - 7 + n]["kind"];
        let receiver = self.local(&kind(1)["Assign"][0])?;
        let carrier = self.local(&kind(2)["Call"]["dest"])?;
        let argument = self.local(&kind(3)["Assign"][0])?;
        let literal = self.local(&kind(6)["Assign"][0])?;
        let subject = self.local(&kind(7)["Call"]["dest"])?;
        let l::StatementKind::Assign(_, l::Rvalue::Ref(reborrow)) = &steps[3].kind else {
            return Err(FLOW.into());
        };
        let l::StatementKind::Assign(_, l::Rvalue::Ref(pattern)) = &steps[6].kind else {
            return Err(FLOW.into());
        };
        let region = &kind(1)["Assign"][0]["ty"]["Untagged"]["Ref"][0];
        let l::Function::Regular(f) = &as_str.call.func;
        if !matches!(steps[0].kind,l::StatementKind::StorageLive(id) if id==receiver)
            || !matches!(steps[4].kind,l::StatementKind::StorageDead(id) if id==receiver)
            || !matches!(steps[5].kind,l::StatementKind::StorageLive(id) if id==literal)
            || !wire_views::body_region(region, self.bound)
            || !wire_views::body_region(&f.generics["regions"][0], self.bound)
            || kind(1)["Assign"][0]["ty"] != shared(region, &place["ty"])
            || kind(2)["Call"]["call"]["args"][0]["Move"] != kind(1)["Assign"][0]
            || !self.view(&kind(2)["Call"]["dest"]["ty"])
            || !matches!(promoted_str::reborrow(reborrow)?.kind,l::PlaceKind::Local(id) if id==carrier)
            || kind(3)["Assign"][1]["Ref"]["place"]["kind"]["Projection"][0]
                != kind(2)["Call"]["dest"]
            || kind(7)["Call"]["call"]["args"][0]["Move"] != kind(3)["Assign"][0]
            || kind(7)["Call"]["call"]["args"][1]["Move"] != kind(6)["Assign"][0]
            || [receiver, carrier, argument, literal, subject]
                .iter()
                .any(|id| *id <= self.args)
            || BTreeSet::from([owner, receiver, carrier, argument, literal, subject]).len() != 6
            || local_place_occurrences(self.raw, receiver) != 2
            || local_place_occurrences(self.raw, carrier) != 3
            || local_place_occurrences(self.raw, argument) != 2
        {
            return Err(FLOW.into());
        }
        promoted_str::literal(pattern, self.records)?;
        plan.origins.insert(
            ptr::from_ref(call),
            Origin {
                owner,
                field,
                receiver,
                carrier,
                argument,
                subject,
            },
        );
        Ok(())
    }
}
