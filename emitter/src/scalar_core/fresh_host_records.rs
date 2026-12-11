//! Source-statement metadata for the optional checked owned host lane.
use super::{Result, l};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) host: l::Id,
    pub(crate) nominal: l::Id,
    pub(crate) owner: l::Id,
    pub(crate) producer: l::Id,
    pub(crate) producer_call: l::Id,
    pub(crate) loan: l::Id,
    pub(crate) forwarded: l::Id,
    pub(crate) borrow_statement: l::Id,
    pub(crate) reborrow_statement: l::Id,
    pub(crate) key: l::Id,
    pub(crate) call: l::Id,
    pub(crate) drop_glue: l::Id,
    pub(crate) normal_drop: l::Id,
    pub(crate) unwind_drop: l::Id,
    pub(crate) owner_end: l::Id,
}

#[derive(Default)]
pub(crate) struct Bound<'a> {
    markers: BTreeSet<l::Id>,
    assignments: BTreeSet<*const l::Statement>,
    drops: BTreeSet<*const l::Statement>,
    calls: BTreeMap<*const l::CallStatement, &'a l::Place>,
}

impl<'a> Bound<'a> {
    pub(crate) fn bind(body: &'a l::Block, raw: &Value, sites: &[Witness]) -> Result<Self> {
        let mut result = Self::default();
        if sites.is_empty() {
            return Ok(result);
        }
        let mut original = BTreeMap::new();
        index(body, &raw["Structured"]["body"], &mut original)?;
        let lookup = |id| {
            original
                .get(&id)
                .copied()
                .ok_or("missing fresh host record statement")
        };
        for site in sites {
            let borrow = lookup(site.borrow_statement)?;
            let forward = lookup(site.reborrow_statement)?;
            let drop = lookup(site.normal_drop)?;
            let call = lookup(site.call)?;
            let (l::StatementKind::Assign(_, l::Rvalue::Ref(loan)), l::StatementKind::Call(call)) =
                (&borrow.kind, &call.kind)
            else {
                return Err("fresh host record statement kind mismatch".into());
            };
            if !matches!(forward.kind, l::StatementKind::Assign(_, l::Rvalue::Ref(_)))
                || !matches!(drop.kind, l::StatementKind::Drop { .. })
                || !result.markers.insert(site.loan)
                || !result.markers.insert(site.forwarded)
                || !result.assignments.insert(ptr::from_ref(borrow))
                || !result.assignments.insert(ptr::from_ref(forward))
                || !result.drops.insert(ptr::from_ref(drop))
                || result
                    .calls
                    .insert(ptr::from_ref(call), &loan.place)
                    .is_some()
            {
                return Err("conflicting fresh host record loan identities".into());
            }
        }
        Ok(result)
    }

    pub(crate) fn cleanup_sites(
        &self,
    ) -> (
        impl Iterator<Item = *const l::CallStatement> + '_,
        impl Iterator<Item = *const l::Statement> + '_,
    ) {
        (self.calls.keys().copied(), self.drops.iter().copied())
    }

    pub(crate) fn marker(&self, local: l::Id) -> bool {
        self.markers.contains(&local)
    }
    pub(crate) fn assignment(&self, statement: &l::Statement) -> bool {
        self.assignments.contains(&ptr::from_ref(statement))
    }
    pub(crate) fn owner(&self, call: &l::CallStatement) -> Option<&'a l::Place> {
        self.calls.get(&ptr::from_ref(call)).copied()
    }
}

fn index<'a>(
    block: &'a l::Block,
    raw: &Value,
    statements: &mut BTreeMap<l::Id, &'a l::Statement>,
) -> Result<()> {
    let originals = raw["statements"]
        .as_array()
        .filter(|original| original.len() == block.statements.len())
        .ok_or("fresh host record requires matching original statement inventory")?;
    for (statement, raw) in block.statements.iter().zip(originals) {
        let id = raw["id"]
            .as_u64()
            .and_then(|id| l::Id::try_from(id).ok())
            .ok_or("missing fresh host record statement identity")?;
        if statements.insert(id, statement).is_some() {
            return Err("duplicate fresh host record statement identity".into());
        }
        match &statement.kind {
            l::StatementKind::Switch(switch) => {
                for (ordinal, branch) in switch.branches.iter().enumerate() {
                    index(
                        branch,
                        &raw["kind"]["Switch"]["branches"][ordinal],
                        statements,
                    )?;
                }
            }
            l::StatementKind::Loop(inner) => index(inner, &raw["kind"]["Loop"], statements)?,
            _ => {}
        }
    }
    Ok(())
}
