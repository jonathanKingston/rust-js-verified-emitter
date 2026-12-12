//! Narrow source evidence for using one host-owned String in readonly comparisons.
//! Host authorization and emission remain separate. Require the original Rust
//! ownership and unwind inventory even though the backend stores text by value.
use super::{Intrinsics, Result, arguments, l, parameters, view};
use crate::scalar_core::{
    RecordContext, host_calls, local_place_occurrences, optional_drops, promoted_str, vectors,
    wire_drop, wire_views,
};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    ptr,
};

#[derive(Clone, Copy)]
pub(crate) struct Role {
    /// The source call in the checked body. It may be the approved declaration.
    pub(crate) source: l::Id,
    /// A boundary declaration already authorized by the caller.
    pub(crate) host: l::Id,
}

pub(crate) struct Contract {
    producer: Role,
    comparison: Role,
    glue: l::Id,
    panic: l::Id,
}

pub(crate) struct Plan {
    views: view::Plan,
    pub(crate) normal_drop: *const l::Statement,
    pub(crate) call_unwinds: BTreeSet<*const l::CallStatement>,
    pub(crate) host_targets: BTreeMap<*const l::CallStatement, l::Id>,
}

impl Plan {
    pub(crate) fn into_text_views(self) -> view::Plan {
        self.views
    }
    pub(crate) fn text_views(&self) -> &view::Plan {
        &self.views
    }
    pub(crate) fn allows_comparison(&self, call: &l::CallStatement) -> bool {
        self.views.host_comparisons.contains(&ptr::from_ref(call))
    }
    pub(crate) fn allows_drop(&self, statement: &l::Statement) -> bool {
        ptr::eq(self.normal_drop, statement)
    }
    pub(crate) fn allows_unwind(&self, call: &l::CallStatement) -> bool {
        self.call_unwinds.contains(&ptr::from_ref(call))
    }
}

impl Contract {
    /// Discover the roles only inside this original source scope. A pair of
    /// signatures alone grants no right to use a borrowed view: the subsequent
    /// body proof checks origins, declaration identity, effects and cleanup.
    pub(crate) fn discover(
        source: &l::Source,
        body: &l::StructuredBody,
        records: &RecordContext<'_>,
    ) -> Result<Option<Self>> {
        if records.host_regions.is_empty() {
            return Ok(None);
        }
        let mut sites = Vec::new();
        call_sites(&body.body, &mut sites);
        let string = &records.owned_text;
        let mut produces = sites.iter().filter(|call| {
            call.call.args.is_empty()
                && string.is_string(call.dest.ty.get())
                && local(&call.dest).is_some_and(|owner| starts_view(&body.body, owner, string))
        });
        let Some(producer) = produces.next() else {
            return Ok(None);
        };
        let mut compares = sites.iter().filter(|call| {
            matches!(call.dest.ty.get(), l::Type::Scalar(l::Scalar::Bool))
                && matches!(call.call.args.as_slice(), [l::Operand::Move(left), l::Operand::Move(right)]
                    if shared_string(string,left.ty.get()) && shared_string(string,right.ty.get()))
        });
        let Some(compare) = compares.next() else {
            return Ok(None);
        };
        let comparison = target(compare);
        if produces.next().is_some() || compares.any(|call| target(call) != comparison) {
            return Err(
                "owned host text requires one original producer and one comparison identity".into(),
            );
        }
        Ok(Some(Self::verify_roles(
            source,
            records,
            authorized_role(source, records, target(producer))?,
            authorized_role(source, records, comparison)?,
        )?))
    }

    pub(crate) fn verify_roles(
        source: &l::Source,
        records: &RecordContext<'_>,
        produce: Role,
        compare: Role,
    ) -> Result<Self> {
        if [produce.host, produce.source]
            .iter()
            .any(|id| [compare.host, compare.source].contains(id))
        {
            return Err("readonly text roles must have distinct source identities".into());
        }
        verify_role(source, records, &produce, Mode::Produce)?;
        verify_role(source, records, &compare, Mode::Compare)?;
        Ok(Self {
            producer: produce,
            comparison: compare,
            glue: records.owned_text.standard_destructor(source)?,
            panic: l::generated_destruct::panic_in_cleanup(source)?
                .ok_or("missing panic-in-cleanup provenance")?,
        })
    }

    pub(crate) fn verify_body(
        &self,
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
        indexed: &vectors::index::Plan,
    ) -> Result<Plan> {
        let statements = &body.body.statements;
        let mut producers = statements
            .iter()
            .enumerate()
            .filter_map(|(position, statement)| {
                let l::StatementKind::Call(call) = &statement.kind else {
                    return None;
                };
                (target(call) == self.producer.source).then_some((position, call))
            });
        let (position, producer) = producers
            .next()
            .ok_or("missing owned host String producer")?;
        let owner = local(&producer.dest).ok_or("owned host String requires one local owner")?;
        let count = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or("missing owned host String body regions")?;
        let locals: BTreeMap<_, _> = body
            .locals
            .locals
            .iter()
            .map(|slot| (slot.index, slot.ty.get()))
            .collect();
        if producers.next().is_some()
            || locals.len() != body.locals.locals.len()
            || owner <= body.locals.arg_count
            || !matches!(position.checked_sub(1).and_then(|before| statements.get(before)),
                Some(l::Statement {kind: l::StatementKind::StorageLive(id)}) if *id == owner)
            || !matches!(locals.get(&owner), Some(ty) if same_string(ty, producer.dest.ty.get(), &records.owned_text))
            || !producer.call.args.is_empty()
            || !call_arguments(producer, 0, count)
        {
            return Err("owned host String requires a fresh checked producer local".into());
        }
        super::super::cleanup_free_call(producer)?;
        let mut ends =
            statements[position + 1..]
                .iter()
                .enumerate()
                .filter_map(|(offset, statement)| match &statement.kind {
                    l::StatementKind::Drop { place, .. } if local(place) == Some(owner) => {
                        Some((position + 1 + offset, statement))
                    }
                    _ => None,
                });
        let (end, normal_drop) = ends.next().ok_or("missing normal owned host String drop")?;
        if ends.next().is_some()
            || !matches!(statements.get(end + 1),
                Some(l::Statement {kind: l::StatementKind::StorageDead(id)}) if *id == owner)
        {
            return Err("owned host String requires one normal drop before storage ends".into());
        }
        let proof = Edges {
            contract: self,
            locals,
            count,
            owner,
            string: &records.owned_text,
        };
        let normal_unwind = proof.drop(normal_drop)?;
        let normal_unwind = serde_json::from_value(normal_unwind.clone())
            .map_err(|_| "malformed normal owned host String cleanup")?;
        proof.resume(&normal_unwind, true)?;
        let mut access = Access {
            appearances: 2,
            borrowed: false,
            calls: BTreeSet::new(),
        };
        proof.walk(&statements[position + 1..end], &mut access)?;
        if !access.borrowed || local_place_occurrences(raw, owner) != access.appearances {
            return Err("owned host String escapes its source lifetime".into());
        }
        let views = view::Plan::build_for_host_text(
            body,
            raw,
            records,
            indexed,
            owner,
            self.comparison.source,
        )?;
        if views.host_comparisons.is_empty()
            || views
                .host_comparisons
                .iter()
                .any(|call| !access.calls.contains(call))
        {
            return Err("readonly host text comparison lacks its owned String cleanup".into());
        }
        let host_targets = std::iter::once((ptr::from_ref(producer), self.producer.host))
            .chain(
                views
                    .host_comparisons
                    .iter()
                    .map(|&call| (call, self.comparison.host)),
            )
            .collect();
        Ok(Plan {
            views,
            normal_drop: ptr::from_ref(normal_drop),
            call_unwinds: access.calls,
            host_targets,
        })
    }
}

fn shared_string(string: &Intrinsics, ty: &l::Type) -> bool {
    matches!(ty,l::Type::Ref(_,inner,l::Mutability::Shared) if string.canonical_str(inner.get()))
}

fn starts_view(block: &l::Block, owner: l::Id, string: &Intrinsics) -> bool {
    block
        .statements
        .iter()
        .any(|statement| match &statement.kind {
            l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) => {
                local(&borrow.place) == Some(owner) && string.is_string(borrow.place.ty.get())
            }
            l::StatementKind::Switch(choice) => choice
                .branches
                .iter()
                .any(|branch| starts_view(branch, owner, string)),
            _ => false,
        })
}

fn call_sites<'a>(block: &'a l::Block, sites: &mut Vec<&'a l::CallStatement>) {
    for statement in &block.statements {
        match &statement.kind {
            l::StatementKind::Call(call) => sites.push(call),
            l::StatementKind::Switch(choice) => {
                for branch in &choice.branches {
                    call_sites(branch, sites);
                }
            }
            // The checked owner plan does not extend across a nested loop.
            _ => {}
        }
    }
}

/// Authenticate the same readonly comparison for a caller with its own
/// checked owned-text loan and cleanup schedule.
pub(super) fn checked_comparison(
    source: &l::Source,
    records: &RecordContext<'_>,
    id: l::Id,
) -> Result<l::Id> {
    let role = authorized_role(source, records, id)?;
    verify_role(source, records, &role, Mode::Compare)?;
    Ok(role.host)
}

/// Result-returning producer, including its original nullary forwarding
/// wrapper. The Result must carry the canonical owned String in its Ok arm.
pub(super) fn checked_text(
    source: &l::Source,
    records: &RecordContext<'_>,
    id: l::Id,
    result: &l::Adt,
) -> Result<l::Id> {
    let [ok, _] = records
        .result_payloads(result)?
        .ok_or("expected a checked text Result")?;
    if !records.owned_text.is_string(ok.get()) {
        return Err("expected the original String payload".into());
    }
    let role = authorized_role(source, records, id)?;
    verify_role(source, records, &role, Mode::CheckedText(result))?;
    Ok(role.host)
}

fn authorized_role(source: &l::Source, records: &RecordContext<'_>, id: l::Id) -> Result<Role> {
    let host = if records.host_regions.contains_key(&id) {
        id
    } else {
        let d = declaration(source, id)?;
        let l::Body::Structured(body) = serde_json::from_value(d.body.clone())
            .map_err(|_| "text role requires an original approved forwarding call")?
        else {
            return Err("text role requires an original approved forwarding call".into());
        };
        let mut calls = body
            .body
            .statements
            .iter()
            .filter_map(|row| match &row.kind {
                l::StatementKind::Call(call) => Some(target(call)),
                _ => None,
            });
        let host = calls
            .next()
            .ok_or("text role requires an original approved forwarding call")?;
        if calls.next().is_some() || !records.host_regions.contains_key(&host) {
            return Err("text role requires an original approved forwarding call".into());
        }
        host
    };
    Ok(Role { source: id, host })
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Produce,
    CheckedText(&'a l::Adt),
    Compare,
}

impl Mode<'_> {
    fn inputs(self) -> usize {
        match self {
            Self::Produce | Self::CheckedText(_) => 0,
            Self::Compare => 2,
        }
    }
    fn result(self, ty: &l::Type, string: &Intrinsics) -> bool {
        match self {
            Self::Produce => string.is_string(ty),
            Self::CheckedText(expected) => matches!(ty, l::Type::Adt(ty) if ty == expected),
            Self::Compare => matches!(ty, l::Type::Scalar(l::Scalar::Bool)),
        }
    }
}

fn declaration(source: &l::Source, id: l::Id) -> Result<&l::Declaration> {
    let mut found = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .filter(|d| d.def_id == id);
    let result = found
        .next()
        .ok_or("missing approved text role declaration")?;
    if found.next().is_some() {
        return Err("duplicate text role declaration identity".into());
    }
    Ok(result)
}

fn signature(decl: &l::Declaration, mode: Mode<'_>, string: &Intrinsics) -> Result<()> {
    let sig: l::Signature = serde_json::from_value(decl.signature.clone())
        .map_err(|_| "malformed text role signature")?;
    let arity = mode.inputs();
    let regions = (0..arity)
        .map(|index| {
            json!({"index":index,"name":null,"variance":"Covariant",
            "mutability":"Unknown","late_bound":true})
        })
        .collect::<Vec<_>>();
    if decl
        .signature
        .as_object()
        .is_none_or(|fields| fields.len() != 5)
        || sig.is_variadic
        || sig.is_unsafe != false
        || sig.abi != "Rust"
        || serde_json::to_value(&decl.generics).ok() != Some(parameters(json!(regions)))
        || sig.inputs.len() != arity
        || sig.inputs.iter().enumerate().any(|(slot, ty)| {
            !matches!(ty.get(),
            l::Type::Ref(r, inner, l::Mutability::Shared) if *r == json!({"Var":{"Free":slot}})
                && string.canonical_str(inner.get()))
        })
        || !mode.result(sig.output.get(), string)
    {
        return Err(
            "text role requires its exact Rust String or readonly comparison signature".into(),
        );
    }
    Ok(())
}

fn verify_role(
    source: &l::Source,
    records: &RecordContext<'_>,
    role: &Role,
    mode: Mode<'_>,
) -> Result<()> {
    let host = declaration(source, role.host)?;
    let string = &records.owned_text;
    let arity = mode.inputs();
    if records.host_regions.get(&role.host) != Some(&arity)
        || !host.item_meta.is_local
        || !host.item_meta.is_extern
        || host.src != "Normal"
        || host.body["Extern"]["definition"] != "Unlinked"
    {
        return Err("text role requires its explicitly approved host declaration".into());
    }
    signature(host, mode, string)?;
    if role.source == role.host {
        return Ok(());
    }
    let closed = declaration(source, role.source)?;
    signature(closed, mode, string)?;
    if !closed.item_meta.is_local || closed.item_meta.is_extern || closed.src != "Normal" {
        return Err("text role requires a closed local forwarding function".into());
    }
    let l::Body::Structured(body) = serde_json::from_value(closed.body.clone())
        .map_err(|_| "malformed text role forwarding body")?
    else {
        return Err("text role requires its original forwarding body".into());
    };
    verify_forwarding(&body, &closed.body, records, role.host, mode)
}

fn verify_forwarding(
    body: &l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
    host: l::Id,
    mode: Mode<'_>,
) -> Result<()> {
    let wrong = || "text role requires an exact single host forwarding call".to_owned();
    let arity = mode.inputs();
    let slots: BTreeMap<_, _> = body
        .locals
        .locals
        .iter()
        .map(|slot| (slot.index, slot.ty.get()))
        .collect();
    let count = raw["Structured"]["bound_body_regions"]
        .as_u64()
        .ok_or_else(wrong)?;
    let statements = &body.body.statements;
    let call_at = 1 + 2 * arity;
    if slots.len() != 1 + 2 * arity
        || slots.len() != body.locals.locals.len()
        || body.locals.arg_count != arity
        || statements.len() != 3 + 4 * arity
        || !matches!(statements[0].kind, l::StatementKind::StorageLive(0))
    {
        return Err(wrong());
    }
    let l::StatementKind::Call(call) = &statements[call_at].kind else {
        return Err(wrong());
    };
    if host_calls::target(call, records)? != Some(host)
        || !call_arguments(call, arity, count)
        || call.call.args.len() != arity
        || local(&call.dest) != Some(0)
        || !slots
            .get(&0)
            .is_some_and(|ty| mode.result(ty, &records.owned_text))
        || !mode.result(call.dest.ty.get(), &records.owned_text)
        || !lifetime_tail(&call.on_unwind.statements, (1..arity + 1).rev(), true)
        || !lifetime_tail(&statements[call_at + 1..], (1..2 * arity + 1).rev(), false)
    {
        return Err(wrong());
    }
    for i in 0..arity {
        let input = i + 1;
        let temp = input + arity;
        let [
            l::Statement {
                kind: l::StatementKind::StorageLive(live),
            },
            l::Statement {
                kind: l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow)),
            },
        ] = &statements[1 + 2 * i..3 + 2 * i]
        else {
            return Err(wrong());
        };
        let base = promoted_str::reborrow(borrow)?;
        let l::Operand::Move(moved) = &call.call.args[i] else {
            return Err(wrong());
        };
        let base_region =
            scoped_str(base.ty.get(), count, &records.owned_text).ok_or_else(wrong)?;
        let dest_region =
            scoped_str(dest.ty.get(), count, &records.owned_text).ok_or_else(wrong)?;
        let meta = &raw["Structured"]["body"]["statements"][2 + 2 * i]["kind"]["Assign"][1]["Ref"];
        if *live != temp
            || local(base) != Some(input)
            || local(dest) != Some(temp)
            || local(moved) != Some(temp)
            || !slots
                .get(&input)
                .is_some_and(|ty| scoped_str(ty, count, &records.owned_text) == Some(base_region))
            || !slots
                .get(&temp)
                .is_some_and(|ty| scoped_str(ty, count, &records.owned_text) == Some(dest_region))
            || scoped_str(moved.ty.get(), count, &records.owned_text) != Some(dest_region)
            || base_region == dest_region
            || meta["place"]["kind"]["Projection"][0]["ty"]
                != meta["ptr_metadata"]["Read"]["kind"]["Projection"][0]["ty"]
        {
            return Err(wrong());
        }
    }
    Ok(())
}

fn lifetime_tail(
    statements: &[l::Statement],
    ids: impl ExactSizeIterator<Item = l::Id>,
    unwind: bool,
) -> bool {
    let len = ids.len();
    statements.len()==len+1
        && statements.iter().zip(ids).all(|(statement,id)|
            matches!(statement.kind,l::StatementKind::StorageDead(actual) if actual==id))
        && matches!((&statements[len].kind,unwind),
            (l::StatementKind::UnwindResume,true)|(l::StatementKind::Return,false))
}

fn scoped_str(ty: &l::Type, count: u64, string: &Intrinsics) -> Option<u64> {
    match ty {
        l::Type::Ref(region, inner, l::Mutability::Shared)
            if wire_views::body_region(region, count) && string.canonical_str(inner.get()) =>
        {
            region["Body"].as_u64()
        }
        _ => None,
    }
}
pub(super) fn call_arguments(call: &l::CallStatement, arity: usize, count: u64) -> bool {
    let l::Function::Regular(callee) = &call.call.func;
    callee.generics.get("regions").is_some_and(|regions| {
        regions.len() == arity
            && regions.iter().all(|r| wire_views::body_region(r, count))
            && serde_json::to_value(&callee.generics).ok()
                == Some(arguments(json!(regions), json!([])))
    }) && call.call.safety == "Inherit"
}
pub(super) fn target(call: &l::CallStatement) -> l::Id {
    let l::Function::Regular(callee) = &call.call.func;
    let l::FunctionKind::Fun(id) = callee.kind;
    id
}
fn local(place: &l::Place) -> Option<l::Id> {
    match place.kind {
        l::PlaceKind::Local(id) => Some(id),
        _ => None,
    }
}
fn same_string(a: &l::Type, b: &l::Type, string: &Intrinsics) -> bool {
    string.is_string(a) && string.is_string(b)
}

struct Access {
    appearances: usize,
    borrowed: bool,
    calls: BTreeSet<*const l::CallStatement>,
}
struct Edges<'a> {
    contract: &'a Contract,
    locals: BTreeMap<l::Id, &'a l::Type>,
    count: u64,
    owner: l::Id,
    string: &'a Intrinsics,
}
impl Edges<'_> {
    fn drop<'stmt>(&self, statement: &'stmt l::Statement) -> Result<&'stmt Value> {
        let l::StatementKind::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &statement.kind
        else {
            return Err("missing original owned String cleanup".into());
        };
        if local(place) != Some(self.owner) || !self.string.is_string(place.ty.get()) {
            return Err("owned String cleanup names another local or type".into());
        }
        wire_drop::check_pointer(
            fn_ptr,
            kind,
            "Conditional",
            self.contract.glue,
            json!([]),
            self.count,
        )
        .map_err(|_| "owned String requires exact generated conditional drop glue")?;
        Ok(on_unwind)
    }

    fn resume(&self, block: &l::Block, owner_is_already_dropped: bool) -> Result<()> {
        let Some((last, tail)) = block.statements.split_last() else {
            return Err("owned String cleanup lacks an original resume".into());
        };
        let suffix = if owner_is_already_dropped {
            tail
        } else {
            let (drop, rest) = tail
                .split_first()
                .ok_or("missing original owned String cleanup")?;
            optional_drops::check_cleanup_termination(
                self.drop(drop)?,
                &self.locals,
                self.contract.panic,
            )
            .map_err(|_| "owned String nested cleanup requires the original panic-in-cleanup")?;
            rest
        };
        let mut seen = BTreeSet::new();
        if !matches!(last.kind, l::StatementKind::UnwindResume)
            || !suffix.iter().all(|statement| {
                matches!(statement.kind,l::StatementKind::StorageDead(id)
                if self.locals.contains_key(&id) && seen.insert(id))
            })
        {
            return Err("owned String cleanup requires exact storage ends and resume".into());
        }
        Ok(())
    }

    fn walk(&self, statements: &[l::Statement], access: &mut Access) -> Result<()> {
        for statement in statements {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if *id == self.owner =>
                {
                    return Err("owned host String storage changed while live".into());
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place))
                    if local(place) == Some(self.owner)
                        && self.string.is_string(place.ty.get()) =>
                {
                    access.appearances += 1;
                }
                l::StatementKind::Assign(_, l::Rvalue::Ref(borrow))
                    if local(&borrow.place) == Some(self.owner) =>
                {
                    if std::mem::replace(&mut access.borrowed, true)
                        || !matches!(borrow.kind, l::BorrowKind::Shared)
                        || !self.string.is_string(borrow.place.ty.get())
                    {
                        return Err("owned host String requires one readonly source borrow".into());
                    }
                    // Pointer metadata, destination and consumption are
                    // certified by the associated String view plan.
                    access.appearances += 1;
                }
                l::StatementKind::Call(call) => {
                    self.resume(&call.on_unwind, false)?;
                    access.calls.insert(ptr::from_ref(call));
                    access.appearances += 1; // the exact original exceptional drop
                }
                l::StatementKind::Switch(choice) => {
                    for branch in &choice.branches {
                        self.walk(&branch.statements, access)?;
                    }
                }
                l::StatementKind::Loop(_)
                | l::StatementKind::Return
                | l::StatementKind::Break(_)
                | l::StatementKind::Continue(_)
                | l::StatementKind::Panic(_)
                | l::StatementKind::UnwindResume
                | l::StatementKind::UnwindTerminate(_)
                | l::StatementKind::UndefinedBehavior => {
                    return Err("owned host String must reach its original normal drop".into());
                }
                _ => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
