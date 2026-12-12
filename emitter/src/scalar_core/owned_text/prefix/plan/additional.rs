//! Charon can place a Copy binding in a common continuation when the
//! opposite branch exits. Reuse the private payload slot for a closed
//! text helper's Option<u32>. The CFG still checks definite initialization.
use super::*;
use crate::scalar_core::{readonly_host_leaf, text_calls};

impl Sites<'_, '_> {
    pub(super) fn additional(
        &self,
        block: &l::Block,
        raw: &Value,
        plan: &mut Plan,
        identity: &Target,
    ) -> Result<()> {
        for (i, s) in block.statements.iter().enumerate() {
            let r = &raw["statements"][i]["kind"];
            match &s.kind {
                l::StatementKind::Loop(body) => {
                    self.additional(body, &r["Loop"], plan, identity)?
                }
                l::StatementKind::Switch(switch) => {
                    for (n, arm) in switch.branches.iter().enumerate() {
                        self.additional(arm, &r["Switch"]["branches"][n], plan, identity)?
                    }
                }
                l::StatementKind::Assign(_, l::Rvalue::Use(l::Operand::Copy(src, _), mode))
                    if matches!(src.kind, l::PlaceKind::Local(_))
                        && crate::scalar_core::promoted_str::shared_ref(src.ty.get()) =>
                {
                    let a = &r["Assign"];
                    let copy = &a[1]["Use"][0]["Copy"];
                    if mode != "Yes"
                        || !self.view(&a[0]["ty"])
                        || !self.view(&copy[0]["ty"])
                        || self.local(&a[0])? == 0
                        || self.local(&copy[0])? == 0
                    {
                        return Err(FLOW.into());
                    }
                    self.copy_proof(&copy[1], identity)?;
                }
                l::StatementKind::Call(call) => {
                    self.origin(block, raw, i, call, plan)?;
                    let l::Type::Adt(a) = call.dest.ty.get() else {
                        continue;
                    };
                    if !self.records.is_optional(a)
                        || self.records.ty(call.dest.ty.get())
                            != Ok(c::Type::Option(c::OptionPayload::UInt(c::UInt::U32)))
                        || text_calls::call(call, self.records, true, Some(self.bound))?.is_none()
                    {
                        continue;
                    }
                    let id = self.local(&r["Call"]["dest"])?;
                    let Some((
                        index,
                        l::Statement {
                            kind: l::StatementKind::Switch(s),
                        },
                    )) =
                        block.statements.iter().enumerate().skip(i + 1).find(
                            |(_, x)| !matches!(x.kind,l::StatementKind::StorageDead(n) if n!=id),
                        )
                    else {
                        continue;
                    };
                    let l::Scrutinee::Discriminant(subject) = &s.data.scrutinee else {
                        continue;
                    };
                    if !matches!(subject.kind,l::PlaceKind::Local(n) if n==id)
                        || !matches!(subject.ty.get(),l::Type::Adt(b) if a==b)
                    {
                        continue;
                    }
                    let (_, some) = optional_records::optional_arms(s, a)?;
                    if !s.branches[some].statements.is_empty() {
                        continue;
                    }
                    let [storage, binding, ..] = &block.statements[index + 1..] else {
                        return Err(FLOW.into());
                    };
                    let l::StatementKind::StorageLive(local) = storage.kind else {
                        return Err(FLOW.into());
                    };
                    let l::StatementKind::Assign(_, l::Rvalue::Use(o @ l::Operand::Copy(..), mode)) =
                        &binding.kind
                    else {
                        return Err(FLOW.into());
                    };
                    let assign = &raw["statements"][index + 2]["kind"]["Assign"];
                    let copy = &assign[1]["Use"][0]["Copy"];
                    let u32_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
                    if local <= self.args
                        || id <= self.args
                        || self.local(&assign[0])? != local
                        || assign[0]["ty"] != u32_ty
                        || mode != "Yes"
                        || copy[0]
                            != json!({"kind":{"Projection":[r["Call"]["dest"],{"Field":[1,0]}]},"ty":u32_ty})
                        || copy[1]
                            != readonly_host_leaf::copy_u32(
                                self.records.pattern_source.ok_or(FLOW)?,
                            )?
                    {
                        return Err(FLOW.into());
                    }
                    let payload = self.count + id;
                    plan.copies.insert(ptr::from_ref(o), (payload, None));
                    if plan
                        .subjects
                        .insert(
                            id,
                            Subject {
                                method: None,
                                payload,
                                reads: 1,
                                split: false,
                            },
                        )
                        .is_some()
                    {
                        return Err(FLOW.into());
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}
