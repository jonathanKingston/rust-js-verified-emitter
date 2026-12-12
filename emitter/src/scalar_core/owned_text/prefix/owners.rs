//! Allocation-only local String temporaries in a checked pattern expression.
//! Conditional drops retain their *slots* after a move. The live payload,
//! separately, is consumed by the Lower environment and CFG transfer.
use super::{Method, Plan, Result, arguments, l, wire_views};
use crate::scalar_core::{RecordContext, optional_records::OwnershipMove};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

const DROP: &str = "string expression requires exact ordered conditional cleanup";
const MOVE: &str = "string expression requires a fresh local and one initialized Move";

#[derive(Default)]
pub(crate) struct Owners {
    moves: BTreeMap<*const l::Statement, OwnershipMove>,
    operands: BTreeSet<*const l::Operand>,
    calls: BTreeSet<*const l::CallStatement>,
    drops: BTreeSet<*const l::Statement>,
}
impl Owners {
    pub(in crate::scalar_core) fn transfer(&self, s: &l::Statement) -> Option<&OwnershipMove> {
        self.moves.get(&ptr::from_ref(s))
    }
    pub(crate) fn consumes(&self, o: &l::Operand) -> bool {
        self.operands.contains(&ptr::from_ref(o))
    }
    pub(crate) fn call(&self, c: &l::CallStatement) -> bool {
        self.calls.contains(&ptr::from_ref(c))
    }
    pub(crate) fn drop_site(&self, s: &l::Statement) -> bool {
        self.drops.contains(&ptr::from_ref(s))
    }
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        plan: &Plan,
    ) -> Result<Self> {
        let mut owners = Self::default();
        if plan.is_empty()
            || !body.locals.locals.iter().any(|local| {
                local.index > body.locals.arg_count && records.owned_text.is_string(local.ty.get())
            })
        {
            return Ok(owners);
        }
        let raw = &raw["Structured"];
        let witness = Scope {
            records,
            plan,
            bound: raw["bound_body_regions"].as_u64().ok_or(DROP)?,
            locals: body
                .locals
                .locals
                .iter()
                .map(|x| (x.index, x.ty.get()))
                .collect(),
            args: body.locals.arg_count,
        };
        witness.walk(&body.body, &raw["body"], vec![], &mut owners)?;
        Ok(owners)
    }
}
struct Scope<'a, 'source> {
    records: &'a RecordContext<'source>,
    plan: &'a Plan,
    locals: BTreeMap<l::Id, &'a l::Type>,
    args: usize,
    bound: u64,
}
#[derive(Clone)]
struct Slot {
    id: l::Id,
    assigned: bool,
    live: bool,
}
impl Scope<'_, '_> {
    fn string(&self, id: l::Id) -> bool {
        self.locals
            .get(&id)
            .is_some_and(|t| self.records.owned_text.is_string(t))
    }
    fn drop(&self, d: &Value, id: l::Id) -> Result<()> {
        let ty = super::adt(self.records.owned_text.string.ok_or(DROP)?, None);
        let region = &d["fn_ptr"]["generics"]["regions"][0];
        let glue = self.records.owned_text.string_glue.ok_or(DROP)?;
        if !self.string(id)
            || d["place"] != json!({"kind":{"Local":id},"ty":ty})
            || d["kind"] != "Conditional"
            || !wire_views::body_region(region, self.bound)
            || d["fn_ptr"]
                != json!({"kind":{"Fun":glue},"generics":arguments(json!([region]),json!([]))})
        {
            return Err(DROP.into());
        }
        Ok(())
    }
    fn unwind(&self, cleanup: &Value, slots: &[Slot], replacement: Option<&Value>) -> Result<()> {
        let mut steps = cleanup["statements"]
            .as_array()
            .ok_or(DROP)?
            .iter()
            .map(|s| &s["kind"]);
        if let Some(next) = replacement
            && steps.next() != Some(next)
        {
            return Err(DROP.into());
        }
        for slot in slots.iter().rev().filter(|s| s.assigned) {
            let d = &steps.next().ok_or(DROP)?["Drop"];
            self.drop(d, slot.id)?;
            self.records
                .option_drops
                .check_double_unwind(&d["on_unwind"], &self.locals)?;
        }
        if steps.next_back() != Some(&json!("UnwindResume")) {
            return Err(DROP.into());
        }
        let mut seen = BTreeSet::new();
        for step in steps {
            let id =
                usize::try_from(step["StorageDead"].as_u64().ok_or(DROP)?).map_err(|_| DROP)?;
            if !self.locals.contains_key(&id)
                || !seen.insert(id)
                || *step != json!({"StorageDead":id})
            {
                return Err(DROP.into());
            }
        }
        Ok(())
    }
    fn walk(
        &self,
        block: &l::Block,
        raw: &Value,
        mut slots: Vec<Slot>,
        owners: &mut Owners,
    ) -> Result<()> {
        for (i, s) in block.statements.iter().enumerate() {
            let original = &raw["statements"][i]["kind"];
            let mut sources = BTreeSet::new();
            let (target, operands) = match &s.kind {
                l::StatementKind::StorageLive(id) if *id > self.args && self.string(*id) => {
                    if slots.iter().any(|s| s.id == *id) {
                        return Err(MOVE.into());
                    }
                    slots.push(Slot {
                        id: *id,
                        assigned: false,
                        live: false,
                    });
                    continue;
                }
                l::StatementKind::StorageDead(id) if *id > self.args && self.string(*id) => {
                    if slots.iter().any(|s| s.id == *id && s.live) {
                        return Err(DROP.into());
                    }
                    slots.retain(|s| s.id != *id);
                    continue;
                }
                l::StatementKind::Loop(body) => {
                    self.walk(body, &original["Loop"], slots.clone(), owners)?;
                    continue;
                }
                l::StatementKind::Switch(switch) => {
                    for (branch, b) in switch.branches.iter().enumerate() {
                        self.walk(
                            b,
                            &original["Switch"]["branches"][branch],
                            slots.clone(),
                            owners,
                        )?;
                    }
                    continue;
                }
                l::StatementKind::Drop { place, .. }
                    if self.records.owned_text.is_string(place.ty.get()) =>
                {
                    let l::PlaceKind::Local(id) = place.kind else {
                        return Err(DROP.into());
                    };
                    let n = slots
                        .iter()
                        .position(|s| s.id == id && s.assigned)
                        .ok_or(DROP)?;
                    let d = &original["Drop"];
                    self.drop(d, id)?;
                    let next = &raw["statements"][i + 1]["kind"];
                    let replace = next["Assign"][0] == d["place"]
                        && next["Assign"][1]["Use"][0].get("Move").is_some();
                    slots[n].assigned = replace;
                    slots[n].live = false;
                    self.unwind(&d["on_unwind"], &slots, replace.then_some(next))?;
                    owners.drops.insert(ptr::from_ref(s));
                    owners.moves.insert(
                        ptr::from_ref(s),
                        OwnershipMove {
                            sources: BTreeSet::from([id]),
                            destination: None,
                        },
                    );
                    continue;
                }
                l::StatementKind::Call(call) => {
                    self.unwind(&original["Call"]["on_unwind"], &slots, None)?;
                    owners.calls.insert(ptr::from_ref(call));
                    if self.plan.method(call) != Some(Method::Add)
                        && call
                            .call
                            .args
                            .iter()
                            .any(|a| self.records.owned_text.is_string(a.ty()))
                    {
                        return Err(MOVE.into());
                    }
                    (&call.dest, call.call.args.as_slice())
                }
                l::StatementKind::Assign(p, l::Rvalue::Use(o, mode)) => {
                    if self.records.owned_text.is_string(o.ty()) && mode != "Yes" {
                        return Err(MOVE.into());
                    }
                    (p, std::slice::from_ref(o))
                }
                l::StatementKind::Assign(p, l::Rvalue::Aggregate(_, args)) => (p, args.as_slice()),
                _ => continue,
            };
            for o in operands
                .iter()
                .filter(|o| self.records.owned_text.is_string(o.ty()))
            {
                let l::Operand::Move(l::Place {
                    kind: l::PlaceKind::Local(id),
                    ..
                }) = o
                else {
                    return Err(MOVE.into());
                };
                let slot = slots
                    .iter_mut()
                    .find(|s| s.id == *id && s.live)
                    .ok_or(MOVE)?;
                slot.live = false;
                sources.insert(*id);
                owners.operands.insert(ptr::from_ref(o));
            }
            let mut destination = None;
            if self.records.owned_text.is_string(target.ty.get()) {
                let l::PlaceKind::Local(id) = target.kind else {
                    return Err(MOVE.into());
                };
                if id != 0 {
                    let slot = slots
                        .iter_mut()
                        .find(|s| s.id == id && !s.live)
                        .ok_or(MOVE)?;
                    if sources.contains(&id) {
                        return Err(MOVE.into());
                    }
                    slot.assigned = true;
                    slot.live = true;
                    destination = Some(id);
                }
            }
            if destination.is_some() || !sources.is_empty() {
                owners.moves.insert(
                    ptr::from_ref(s),
                    OwnershipMove {
                        sources,
                        destination,
                    },
                );
            }
        }
        Ok(())
    }
}
