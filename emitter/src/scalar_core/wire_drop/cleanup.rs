//! Narrow source ownership facts for an occupied private product on the
//! exceptional edge of a checked wire length or index observation.
use super::{RecordContext, Result, l};
use crate::scalar_core::local_place_occurrences;
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[derive(Default)]
pub(crate) struct Cleanup {
    edges: BTreeMap<*const l::Block, Result<()>>,
    quiet_calls: BTreeSet<*const l::CallStatement>,
    quiet_drops: BTreeSet<*const l::Statement>,
    owned_member_moves: BTreeMap<*const l::Statement, l::Id>,
    loop_pushes: BTreeMap<*const l::Statement, *const l::CallStatement>,
}

mod append_release;
mod loop_owner;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Allocation {
    LiveUninitialized,
    Initialized(Option<l::Id>),
    LoopExit(Option<l::Id>),
    Unknown,
}

type Live = BTreeMap<l::Id, Allocation>;

struct Witness<'a, 'source> {
    records: &'a RecordContext<'source>,
    owned: BTreeSet<l::Id>,
    locals: BTreeMap<l::Id, &'a l::Type>,
    bound: u64,
    arguments: usize,
    reservations: loop_owner::Reservations,
}

impl Cleanup {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let mut plan = Self::default();
        if !records.wire_scope && records.owned_traversal.is_none() {
            return Ok(plan);
        }
        if records.text_fold(body) {
            // A text fold has no product accumulator. Revalidate all string
            // owners and drops on this exact deserialization before using
            // the certified unwind edge for either vector observation.
            use crate::scalar_core::owned_text::prefix;
            let expressions = prefix::Plan::build(body, raw, records)?;
            let owners = prefix::Owners::build(body, raw, records, &expressions)?;
            fn visit(block: &l::Block, owners: &prefix::Owners, out: &mut Cleanup) -> Result<()> {
                for step in &block.statements {
                    match &step.kind {
                        l::StatementKind::Call(call) if owners.call(call) => {
                            out.edges.insert(ptr::from_ref(&call.on_unwind), Ok(()));
                        }
                        l::StatementKind::Call(_) => {
                            return Err("text traversal missing certified cleanup".into());
                        }
                        l::StatementKind::Switch(sw) => {
                            for arm in &sw.branches {
                                visit(arm, owners, out)?;
                            }
                        }
                        l::StatementKind::Loop(rows) => visit(rows, owners, out)?,
                        _ => {}
                    }
                }
                Ok(())
            }
            visit(&body.body, &owners, &mut plan)?;
            return Ok(plan);
        }
        let locals: BTreeMap<_, _> = body
            .locals
            .locals
            .iter()
            .map(|local| (local.index, local.ty.get()))
            .collect();
        // The only permitted alias is a lexically retired projected Vec
        // reservation. Any other borrow still excludes the entire owner.
        let (borrowed, reservations) = loop_owner::borrows(body, raw, records, &locals);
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
            arguments: body.locals.arg_count,
            reservations,
        };
        plan.walk(&body.body, &original["body"], &witness, &mut Live::new())?;
        Ok(plan)
    }

    pub(crate) fn certified(&self, block: &l::Block) -> Result<bool> {
        self.edges
            .get(&ptr::from_ref(block))
            .map(|result| {
                result.as_ref().map_err(String::clone)?;
                Ok(true)
            })
            .unwrap_or(Ok(false))
    }

    #[allow(dead_code)] // Bound by the projected Vec lowering.
    pub(crate) fn loop_push(&self, reservation: &l::Statement) -> Option<*const l::CallStatement> {
        self.loop_pushes.get(&ptr::from_ref(reservation)).copied()
    }

    #[allow(dead_code)] // Bound by owned aggregate lowering.
    pub(crate) fn owned_member_move(&self, statement: &l::Statement) -> Option<l::Id> {
        self.owned_member_moves
            .get(&ptr::from_ref(statement))
            .copied()
    }

    pub(crate) fn into_quiet_sites(
        self,
    ) -> (
        BTreeSet<*const l::CallStatement>,
        BTreeSet<*const l::Statement>,
    ) {
        (self.quiet_calls, self.quiet_drops)
    }

    fn record(
        &mut self,
        call: &l::CallStatement,
        witness: &Witness<'_, '_>,
        live: &Live,
        loop_carried: bool,
    ) -> Result<()> {
        if let Some(result) = witness.cleanup(call, live, loop_carried) {
            let text = &witness.records.owned_text;
            if result.is_ok()
                && (text.validate_as_str_call(call, true)?
                    || text.validate_str_method(call, true)?.is_some()
                    || text.validate_from_str_call(call, true)?
                    || witness.loop_return_constructor(call, live))
            {
                self.quiet_calls.insert(ptr::from_ref(call));
            }
            self.edges.insert(ptr::from_ref(&call.on_unwind), result);
        }
        Ok(())
    }

    fn normal_drop(
        &mut self,
        statement: &l::Statement,
        witness: &Witness<'_, '_>,
        owner: l::Id,
    ) -> Result<bool> {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &statement.kind
        else {
            return Ok(false);
        };
        let Some((id, adt)) = witness.local_type(place) else {
            return Ok(false);
        };
        if id != owner {
            return Ok(false);
        }
        let cleanup: l::Block = serde_json::from_value(on_unwind.clone())
            .map_err(|_| "private loop normal drop has invalid cleanup")?;
        if !witness.storage_and_resume(&cleanup)
            || !witness
                .records
                .wire_releases
                .accepts(adt, fn_ptr, kind, witness.bound)?
        {
            return Err(
                "private loop normal drop requires exact allocation-only release and resume".into(),
            );
        }
        self.quiet_drops.insert(ptr::from_ref(statement));
        Ok(true)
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
                    self.record(call, witness, live, false)?;
                    let fresh = witness.fresh(&call.dest, live);
                    forget_accessed(live, &kind["dest"]);
                    if let Some(id) = fresh {
                        live.insert(
                            id,
                            Allocation::Initialized(Witness::zero_argument_constructor(call)),
                        );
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
                        live.insert(id, Allocation::Initialized(None));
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
                    let original = &raw["kind"]["Loop"];
                    self.walk(body, original, witness, &mut Live::new())?;
                    let mut exits = Live::new();
                    for (&owner, &phase) in live.iter() {
                        if let Allocation::Initialized(constructor) = phase
                            && let Some(proof) = loop_owner::prove(body, original, witness, owner)?
                        {
                            if proof.occupied_exit {
                                exits.insert(owner, Allocation::LoopExit(constructor));
                            }
                            self.edges.extend(proof.cleanup.edges);
                            self.quiet_calls.extend(proof.cleanup.quiet_calls);
                            self.quiet_drops.extend(proof.cleanup.quiet_drops);
                            self.owned_member_moves
                                .extend(proof.cleanup.owned_member_moves);
                            self.loop_pushes.extend(proof.cleanup.loop_pushes);
                        }
                    }
                    *live = exits;
                }
                l::StatementKind::Drop { place, .. } => {
                    if let Some((owner, _)) = witness.local_type(place)
                        && matches!(live.get(&owner), Some(Allocation::LoopExit(_)))
                        && self.normal_drop(statement, witness, owner)?
                    {
                        live.remove(&owner);
                    } else {
                        forget_accessed(live, raw);
                    }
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

    fn zero_argument_constructor(call: &l::CallStatement) -> Option<l::Id> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(function) = target.kind;
        (call.call.safety == "Inherit"
            && call.call.args.is_empty()
            && target.generics.len() == 4
            && ["regions", "types", "const_generics", "trait_refs"]
                .iter()
                .all(|key| target.generics.get(*key).is_some_and(Vec::is_empty)))
        .then_some(function)
    }

    fn loop_return_constructor(&self, call: &l::CallStatement, live: &Live) -> bool {
        let Some((0, returned)) = self.local_type(&call.dest) else {
            return false;
        };
        let [
            l::Statement {
                kind: l::StatementKind::Drop { place, .. },
            },
            ..,
        ] = call.on_unwind.statements.as_slice()
        else {
            return false;
        };
        let Some((owner, original)) = self.local_type(place) else {
            return false;
        };
        returned == original
            && matches!(live.get(&owner), Some(Allocation::LoopExit(Some(function)))
            if Self::zero_argument_constructor(call) == Some(*function))
    }

    fn same_storage_ends(nested: &Value, lifetimes: &[l::Statement]) -> Result<()> {
        let ends = nested["statements"]
            .as_array()
            .and_then(|statements| statements.split_last())
            .map(|(_, ends)| ends)
            .ok_or("missing private loop cleanup termination")?;
        if lifetimes
            .iter()
            .map(|statement| match statement.kind {
                l::StatementKind::StorageDead(id) => Some(id as u64),
                _ => None,
            })
            .ne(ends
                .iter()
                .map(|statement| statement["kind"]["StorageDead"].as_u64()))
        {
            return Err("private loop wire cleanup requires identical ordered storage ends".into());
        }
        Ok(())
    }

    fn storage_and_resume(&self, block: &l::Block) -> bool {
        let mut dead = BTreeSet::new();
        block.statements.split_last().is_some_and(|(last, prefix)| {
            matches!(last.kind, l::StatementKind::UnwindResume)
                && prefix.iter().all(|statement| {
                    matches!(statement.kind, l::StatementKind::StorageDead(id)
                    if self.locals.contains_key(&id) && dead.insert(id))
                })
        })
    }

    fn cleanup(
        &self,
        call: &l::CallStatement,
        live: &Live,
        loop_carried: bool,
    ) -> Option<Result<()>> {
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
        if !matches!(
            live.get(&id),
            Some(Allocation::Initialized(_) | Allocation::LoopExit(_))
        ) {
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
                        .check_double_unwind(on_unwind, &self.locals)?;
                    if loop_carried {
                        Self::same_storage_ends(on_unwind, lifetimes)?;
                    }
                    Ok(())
                }),
        )
    }
}
