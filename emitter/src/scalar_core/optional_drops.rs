//! Recognize vacuous generated drops of an Option whose None tag is known.
use super::{RecordContext, Result, l, local_place_occurrences, optional_records};
use crate::option_bindings::NONE_TAG;
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[derive(Default)]
pub(crate) struct Intrinsics {
    glue: Option<l::Id>,
    panic_in_cleanup: Option<l::Id>,
}

impl Intrinsics {
    #[allow(dead_code)] // Only shared-unit discovery populates source metadata.
    pub(crate) fn identify(source: &l::Source, option: Option<l::Id>) -> Result<Self> {
        let Some(option) = option else {
            return Ok(Self::default());
        };
        let self_type = json!({"Untagged":{"Adt":{"id":option,"builtin":null,"generics":{
            "regions":[],"const_generics":[],"trait_refs":[],
            "types":[{"Untagged":{"TypeVar":{"Free":0}}}]
        }}}});
        let mut glue = None;
        for entry in source.translated.trait_impls.iter().flatten() {
            if entry["src"] != "Builtin"
                || entry["impl_trait"]["generics"]["types"] != json!([self_type])
            {
                continue;
            }
            let id = l::generated_destruct::check(source, entry)?;
            if glue.replace(id).is_some() {
                return Err("duplicate generated Option destructor".into());
            }
        }
        Ok(Self {
            glue,
            panic_in_cleanup: l::generated_destruct::panic_in_cleanup(source)?,
        })
    }

    fn check_drop(&self, function: &Value, kind: &Value, adt: &l::Adt, bound: u64) -> Result<()> {
        let id = self.glue.ok_or("missing generated Option destructor")?;
        let regions = &function["generics"]["regions"];
        let types = adt
            .generics
            .get("types")
            .ok_or("missing known empty Option payload type")?;
        if kind != "Conditional"
            || !matches!(regions.as_array().map(Vec::as_slice), Some([region])
                if region.as_object().is_some_and(|r| r.len() == 1)
                    && region["Body"].as_u64().is_some_and(|i| i < bound))
            || function
                != &json!({"kind":{"Fun":id}, "generics":{
                    "regions":regions, "types":types, "const_generics":[], "trait_refs":[]
                }})
        {
            return Err("known empty Option requires exact conditional drop glue".into());
        }
        Ok(())
    }

    fn check_double_unwind(
        &self,
        cleanup: &Value,
        locals: &BTreeMap<l::Id, &l::Type>,
    ) -> Result<()> {
        let panic = self
            .panic_in_cleanup
            .ok_or("missing panic-in-cleanup provenance")?;
        let expected = json!({"UnwindTerminate":["InCleanup",{"id":panic,
            "generics":{"regions":[],"types":[],"const_generics":[],"trait_refs":[]}
        }]});
        let (last, prefix) = cleanup["statements"]
            .as_array()
            .and_then(|statements| statements.split_last())
            .ok_or("missing known empty Option cleanup termination")?;
        let mut dead = BTreeSet::new();
        if last["kind"] != expected
            || !prefix.iter().all(|statement| {
                let kind = &statement["kind"];
                kind.as_object().is_some_and(|kind| kind.len() == 1)
                    && kind["StorageDead"]
                        .as_u64()
                        .and_then(|id| l::Id::try_from(id).ok())
                        .is_some_and(|id| locals.contains_key(&id) && dead.insert(id))
            })
        {
            return Err("known empty Option cleanup termination mismatch".into());
        }
        Ok(())
    }
}

#[derive(Default)]
pub(crate) struct Plan {
    calls: BTreeSet<*const l::CallStatement>,
    drops: BTreeSet<*const l::Statement>,
}

type Empty<'a> = BTreeMap<l::Id, &'a l::Adt>;

impl Plan {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let mut plan = Self::default();
        if records.option_declaration.is_some() {
            let body_json = &raw["Structured"];
            let bound = body_json["bound_body_regions"].as_u64().unwrap_or(0);
            let locals = body
                .locals
                .locals
                .iter()
                .map(|local| (local.index, local.ty.get()))
                .collect();
            let witness = Witness {
                records,
                bound,
                locals,
            };
            plan.walk(&body.body, &body_json["body"], &witness, BTreeMap::new())?;
        }
        Ok(plan)
    }

    pub(crate) fn call_has_empty_cleanup(&self, call: &l::CallStatement) -> bool {
        self.calls.contains(&ptr::from_ref(call))
    }

    pub(super) fn is_empty_drop(&self, statement: &l::Statement) -> bool {
        self.drops.contains(&ptr::from_ref(statement))
    }

    fn walk<'a>(
        &mut self,
        block: &'a l::Block,
        raw: &Value,
        witness: &Witness<'_, '_>,
        mut empty: Empty<'a>,
    ) -> Result<()> {
        let originals = raw["statements"]
            .as_array()
            .ok_or("missing original Option block")?;
        if originals.len() != block.statements.len() {
            return Err("original Option statement inventory mismatch".into());
        }
        for (statement, original) in block.statements.iter().zip(originals) {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id) => {
                    empty.remove(id);
                    continue;
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(_)) => continue,
                l::StatementKind::Switch(switch) => {
                    let raw_switch = &original["kind"]["Switch"];
                    let mut matched_none = None;
                    if let l::Scrutinee::Discriminant(place) = &switch.data.scrutinee
                        && let l::PlaceKind::Local(id) = place.kind
                        && let l::Type::Adt(adt) = place.ty.get()
                        && witness.records.is_optional(adt)
                    {
                        witness.records.optional_payload(adt)?;
                        let (none, _) = optional_records::optional_arms(switch, adt)?;
                        matched_none = Some((none, id, adt));
                        empty.remove(&id);
                    }
                    for (arm, branch) in switch.branches.iter().enumerate() {
                        let mut input = empty.clone();
                        if let Some((none, local, adt)) = matched_none
                            && arm == none
                            && witness.local_type(local, adt)
                        {
                            input.insert(local, adt);
                        }
                        self.walk(branch, &raw_switch["branches"][arm], witness, input)?;
                    }
                    // No absence fact is carried across a join.
                    empty.clear();
                    continue;
                }
                l::StatementKind::Loop(_) => {
                    empty.clear();
                    continue;
                }
                l::StatementKind::Call(call) => {
                    let call_json = &original["kind"]["Call"]["call"];
                    empty.retain(|&id, _| local_place_occurrences(call_json, id) == 0);
                    if witness.check_call_cleanup(call, &empty)? {
                        self.calls.insert(ptr::from_ref(call));
                    }
                    empty.retain(|&id, _| {
                        local_place_occurrences(&original["kind"]["Call"]["dest"], id) == 0
                    });
                    continue;
                }
                l::StatementKind::Drop {
                    place,
                    fn_ptr,
                    kind,
                    on_unwind,
                } => {
                    if let Some((id, adt)) = witness.empty_place(place, &empty) {
                        witness.records.option_drops.check_drop(
                            fn_ptr,
                            kind,
                            adt,
                            witness.bound,
                        )?;
                        let cleanup: l::Block = serde_json::from_value(on_unwind.clone())
                            .map_err(|_| "invalid known empty Option unwind")?;
                        if !witness.storage_and_resume(&cleanup) {
                            return Err(
                                "known empty Option requires storage cleanup and resume".into()
                            );
                        }
                        self.drops.insert(ptr::from_ref(statement));
                        empty.remove(&id);
                        continue;
                    }
                }
                _ => {}
            }
            empty.retain(|&id, _| local_place_occurrences(original, id) == 0);
            if let l::StatementKind::Assign(
                dest,
                l::Rvalue::Aggregate(l::Aggregate::Adt(adt, Some(NONE_TAG), None), operands),
            ) = &statement.kind
                && operands.is_empty()
                && witness.records.is_optional(adt)
                && let l::PlaceKind::Local(id) = dest.kind
                && matches!(dest.ty.get(), l::Type::Adt(actual) if actual == adt)
                && witness.local_type(id, adt)
            {
                witness.records.optional_payload(adt)?;
                empty.insert(id, adt);
            }
        }
        Ok(())
    }
}

struct Witness<'a, 'source> {
    records: &'a RecordContext<'source>,
    bound: u64,
    locals: BTreeMap<l::Id, &'a l::Type>,
}

impl Witness<'_, '_> {
    fn local_type(&self, id: l::Id, expected: &l::Adt) -> bool {
        matches!(self.locals.get(&id), Some(l::Type::Adt(adt)) if adt == expected)
    }

    fn empty_place<'a>(&self, place: &l::Place, empty: &Empty<'a>) -> Option<(l::Id, &'a l::Adt)> {
        let l::PlaceKind::Local(id) = place.kind else {
            return None;
        };
        let expected = *empty.get(&id)?;
        matches!(place.ty.get(), l::Type::Adt(adt) if adt == expected).then_some((id, expected))
    }

    fn storage_and_resume(&self, block: &l::Block) -> bool {
        block.statements.split_last().is_some_and(|(last, prefix)| {
            matches!(last.kind, l::StatementKind::UnwindResume) && prefix.iter().all(|s| {
                matches!(s.kind, l::StatementKind::StorageDead(id) if self.locals.contains_key(&id))
            })
        })
    }

    fn check_call_cleanup(&self, call: &l::CallStatement, empty: &Empty<'_>) -> Result<bool> {
        let l::Function::Regular(reference) = &call.call.func;
        let l::FunctionKind::Fun(id) = reference.kind;
        if self.records.host_regions.contains_key(&id) {
            return Ok(false);
        }
        let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
            return Ok(false);
        };
        if !matches!(last.kind, l::StatementKind::UnwindResume) {
            return Ok(false);
        }
        let mut dropped = BTreeSet::new();
        let mut dead = BTreeSet::new();
        for statement in prefix {
            match &statement.kind {
                l::StatementKind::StorageDead(id)
                    if self.locals.contains_key(id) && dead.insert(*id) => {}
                l::StatementKind::Drop {
                    place,
                    fn_ptr,
                    kind,
                    on_unwind,
                } => {
                    let Some((id, adt)) = self.empty_place(place, empty) else {
                        return Ok(false);
                    };
                    if dead.contains(&id) || !dropped.insert(id) {
                        return Err(
                            "known empty Option cleanup repeats or follows storage death".into(),
                        );
                    }
                    self.records
                        .option_drops
                        .check_drop(fn_ptr, kind, adt, self.bound)?;
                    self.records
                        .option_drops
                        .check_double_unwind(on_unwind, &self.locals)?;
                }
                _ => return Ok(false),
            }
        }
        Ok(!dropped.is_empty())
    }
}
