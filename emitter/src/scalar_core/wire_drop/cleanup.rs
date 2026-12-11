//! Narrow source ownership facts for an occupied private product on the
//! exceptional edge of a checked wire length or index observation.
use super::{RecordContext, Result, l};
use crate::scalar_core::{local_place_occurrences, optional_drops::borrowed_locals};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[derive(Default)]
pub(crate) struct Cleanup(BTreeMap<*const l::Block, Result<()>>);

#[derive(Clone, Copy, PartialEq, Eq)]
enum Allocation {
    LiveUninitialized,
    Initialized,
    Unknown,
}

type Live = BTreeMap<l::Id, Allocation>;

struct Witness<'a, 'source> {
    records: &'a RecordContext<'source>,
    owned: BTreeSet<l::Id>,
    locals: BTreeMap<l::Id, &'a l::Type>,
    bound: u64,
}

impl Cleanup {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let mut plan = Self::default();
        if !records.wire_scope {
            return Ok(plan);
        }
        // Do not infer a reference death from a Rust borrow's last apparent use.
        // This first rule applies only to products never borrowed in this function.
        let borrowed = borrowed_locals(&body.body);
        let locals: BTreeMap<_, _> = body
            .locals
            .locals
            .iter()
            .map(|local| (local.index, local.ty.get()))
            .collect();
        let owned = locals
            .iter()
            .filter_map(|(&id, &ty)| {
                let l::Type::Adt(adt) = ty else {
                    return None;
                };
                (id > body.locals.arg_count
                    && !records.is_wire(ty)
                    && records.wire_releases.candidate(adt.id)
                    && !borrowed.contains(&id))
                .then_some(id)
            })
            .collect::<BTreeSet<_>>();
        if owned.is_empty() {
            return Ok(plan);
        }
        let original = &raw["Structured"];
        let witness = Witness {
            records,
            owned,
            locals,
            bound: original["bound_body_regions"].as_u64().unwrap_or(0),
        };
        plan.walk(&body.body, &original["body"], &witness, &mut Live::new())?;
        Ok(plan)
    }

    pub(crate) fn certified(&self, block: &l::Block) -> Result<bool> {
        self.0
            .get(&ptr::from_ref(block))
            .map(|result| {
                result.as_ref().map_err(String::clone)?;
                Ok(true)
            })
            .unwrap_or(Ok(false))
    }

    fn walk(
        &mut self,
        block: &l::Block,
        raw: &Value,
        witness: &Witness<'_, '_>,
        live: &mut Live,
    ) -> Result<()> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original cleanup scope")?;
        if originals.len() != block.statements.len() {
            return Err("private cleanup source statement inventory mismatch".into());
        }
        for (statement, raw) in block.statements.iter().zip(originals) {
            match &statement.kind {
                l::StatementKind::StorageLive(id) if witness.owned.contains(id) => {
                    live.entry(*id)
                        .and_modify(|phase| *phase = Allocation::Unknown)
                        .or_insert(Allocation::LiveUninitialized);
                }
                l::StatementKind::StorageDead(id) => {
                    live.remove(id);
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => {}
                l::StatementKind::Call(call) => {
                    // Call argument transfers precede any unwind. The result is
                    // fresh ownership only on the ordinary successor.
                    let kind = &raw["kind"]["Call"];
                    forget_accessed(live, &kind["call"]);
                    if let Some(result) = witness.cleanup(call, live) {
                        self.0.insert(ptr::from_ref(&call.on_unwind), result);
                    }
                    let fresh = witness.fresh(&call.dest, live);
                    forget_accessed(live, &kind["dest"]);
                    if let Some(id) = fresh {
                        live.insert(id, Allocation::Initialized);
                    }
                }
                l::StatementKind::Assign(dest, value) => {
                    let fresh = if matches!(value,l::Rvalue::Aggregate(l::Aggregate::Adt(owned,None,None),_)
                        if matches!(dest.ty.get(),l::Type::Adt(actual) if actual==owned))
                        && let Some(id) = witness.fresh(dest, live)
                        && local_place_occurrences(&raw["kind"]["Assign"][1], id) == 0
                    {
                        Some(id)
                    } else {
                        None
                    };
                    forget_accessed(live, raw);
                    if let Some(id) = fresh {
                        live.insert(id, Allocation::Initialized);
                    }
                }
                l::StatementKind::Switch(switch) => {
                    let raw_switch = &raw["kind"]["Switch"];
                    forget_accessed(live, &raw_switch["data"]);
                    for (arm, branch) in switch.branches.iter().enumerate() {
                        self.walk(
                            branch,
                            &raw_switch["branches"][arm],
                            witness,
                            &mut live.clone(),
                        )?;
                    }
                    // No facts are inferred at a join from one particular arm.
                    live.clear();
                }
                l::StatementKind::Loop(body) => {
                    // Back-edge ownership requires a separate dataflow proof.
                    self.walk(body, &raw["kind"]["Loop"], witness, &mut Live::new())?;
                    live.clear();
                }
                _ => forget_accessed(live, raw),
            }
        }
        Ok(())
    }
}

fn forget_accessed(live: &mut Live, raw: &Value) {
    live.retain(|&id, _| local_place_occurrences(raw, id) == 0);
}

impl Witness<'_, '_> {
    fn local_type(&self, place: &l::Place) -> Option<(l::Id, &l::Adt)> {
        let (l::PlaceKind::Local(id), l::Type::Adt(adt)) = (&place.kind, place.ty.get()) else {
            return None;
        };
        let Some(l::Type::Adt(actual)) = self.locals.get(id) else {
            return None;
        };
        (actual == adt).then_some((*id, actual))
    }

    fn fresh(&self, place: &l::Place, live: &Live) -> Option<l::Id> {
        let (id, _) = self.local_type(place)?;
        (live.get(&id) == Some(&Allocation::LiveUninitialized)).then_some(id)
    }

    fn cleanup(&self, call: &l::CallStatement, live: &Live) -> Option<Result<()>> {
        let (last, prefix) = call.on_unwind.statements.split_last()?;
        if !matches!(last.kind, l::StatementKind::UnwindResume) {
            return None;
        }
        let (first, lifetimes) = prefix.split_first()?;
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &first.kind
        else {
            return None;
        };
        let (id, adt) = self.local_type(place)?;
        if live.get(&id) != Some(&Allocation::Initialized) {
            return None;
        }
        let mut ends = BTreeSet::new();
        if !lifetimes.iter().all(|s| {
            matches!(s.kind,l::StatementKind::StorageDead(local)
            if self.locals.contains_key(&local) && ends.insert(local))
        }) {
            return Some(Err("private wire cleanup requires one generated drop followed by known storage ends and resume".into()));
        }
        Some(
            self.records
                .wire_releases
                .accepts(adt, fn_ptr, kind, self.bound)
                .and_then(|accepted| {
                    if !accepted {
                        return Err(
                            "private wire cleanup lacks an allocation-only destructor witness"
                                .into(),
                        );
                    }
                    self.records
                        .option_drops
                        .check_double_unwind(on_unwind, &self.locals)
                }),
        )
    }
}
