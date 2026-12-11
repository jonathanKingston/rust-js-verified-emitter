//! A short-lived shared String view with no escaping source loan.
pub(crate) mod method;
use super::{Intrinsics, Result, adt, l, parameters, signature, tag};
use crate::scalar_core::{RecordContext, local_place_occurrences, promoted_str, wire_views};
use method::Method;
use serde_json::{Value, json};
use std::collections::BTreeSet;

pub(super) fn check_declaration(decl: &l::Declaration, string: &Value, view: &Value) -> Result<()> {
    let region = json!({"Var":{"Free":0}});
    let inherent = json!({"Impl":{"Ty":{
        "params":parameters(json!([])),"skip_binder":string,"kind":"InherentImplBlock"
    }}});
    let scope = parameters(json!([{"index":0,"name":null,"variance":"Invariant",
        "mutability":"Unknown","late_bound":true}]));
    if decl.item_meta.diagnostic_item != "string_as_str"
        || decl.item_meta.is_local
        || decl.item_meta.is_extern
        || !matches!(decl.item_meta.name.as_slice(), [a,b,l::PathPart::Other(source),m]
            if a.ident()==Some("alloc") && b.ident()==Some("string")
                && source==&inherent && m.ident()==Some("as_str"))
        || decl.src != json!({"InherentImpl":{"self_ty":string}})
        || serde_json::to_value(&decl.generics).ok() != Some(scope)
        || decl.signature
            != signature(
                tag(json!({"Ref":[region,string,"Shared"]})),
                tag(json!({"Ref":[region,view,"Shared"]})),
            )
        || decl.body != "Opaque"
    {
        return Err("String::as_str declaration identity or signature mismatch".into());
    }
    Ok(())
}

fn shared_ref(t: &l::Type) -> Option<(&Value, &l::Adt)> {
    match t {
        l::Type::Ref(region, inner, l::Mutability::Shared) => match inner.get() {
            l::Type::Adt(adt) => Some((region, adt)),
            _ => None,
        },
        _ => None,
    }
}

fn same_ref(left: &l::Type, right: &l::Type) -> bool {
    shared_ref(left).is_some() && shared_ref(left) == shared_ref(right)
}

fn scoped(t: &l::Type, bound: u64) -> bool {
    shared_ref(t).is_some_and(|(region, _)| wire_views::body_region(region, bound))
}

impl Intrinsics {
    pub(crate) fn validate_as_str_call(
        &self,
        call: &l::CallStatement,
        checked_cleanup: bool,
    ) -> Result<bool> {
        let l::Function::Regular(target) = &call.call.func;
        let l::FunctionKind::Fun(id) = target.kind;
        let Some(check) = self.as_str.get(&id) else {
            return Ok(false);
        };
        check.clone()?;
        let [l::Operand::Move(receiver)] = call.call.args.as_slice() else {
            return Err("String::as_str requires one moved shared loan".into());
        };
        if !method::exact_body_arguments(target)
            || !matches!(&receiver.kind, l::PlaceKind::Local(_))
            || !matches!(receiver.ty.get(), l::Type::Ref(_, inner, l::Mutability::Shared)
                if self.is_string(inner.get()))
            || !matches!(call.dest.kind, l::PlaceKind::Local(_))
            || !promoted_str::shared_ref(call.dest.ty.get())
            || !matches!(shared_ref(call.dest.ty.get()), Some((_, adt)) if Some(adt.id) == self.str_view)
            || call.call.safety != "Inherit"
        {
            return Err("String::as_str call instantiation or place mismatch".into());
        }
        if !checked_cleanup {
            super::super::cleanup_free_call(call)?;
        }
        Ok(true)
    }
}

pub(super) fn owner(borrow: &l::Borrow, records: &RecordContext<'_>) -> Result<l::Id> {
    if !matches!(borrow.kind, l::BorrowKind::Shared)
        || !records.owned_text.is_string(borrow.place.ty.get())
    {
        return Err("String::as_str requires an immutable String borrow".into());
    }
    let unit = records
        .owned_text
        .view_unit
        .ok_or("missing String view unit declaration")?;
    if borrow.ptr_metadata
        != json!({"Const":tag(json!({
            "kind":{"Adt":[null,[]]},"ty":adt(unit,Some("Tuple"))
        }))})
    {
        return Err("String::as_str loan requires exact unit pointer metadata".into());
    }
    match &borrow.place.kind {
        l::PlaceKind::Local(id) => Ok(*id),
        l::PlaceKind::Projection(base, l::Projection::Field(None, _))
            if records.is_wire(base.ty.get()) =>
        {
            match &base.kind {
                l::PlaceKind::Local(id) => Ok(*id),
                l::PlaceKind::Projection(loan, l::Projection::Deref) => {
                    let l::PlaceKind::Local(id) = loan.kind else {
                        return Err("String view requires a checked wire loan".into());
                    };
                    if !matches!(loan.ty.get(),l::Type::Ref(_,inner,l::Mutability::Shared)
                        if wire_views::same_record(inner.get(),base.ty.get()))
                    {
                        return Err("String view requires a checked wire loan".into());
                    }
                    Ok(id)
                }
                _ => Err("String view requires a direct checked wire field".into()),
            }
        }
        _ => Err("String view requires a local String or direct checked wire field".into()),
    }
}

#[derive(Default)]
pub(crate) struct Plan {
    pub(crate) loans: BTreeSet<l::Id>,
    methods: BTreeSet<(l::Id, l::Id)>,
}

impl Plan {
    pub(crate) fn includes_method(&self, argument: &l::Place, result: &l::Place) -> bool {
        matches!(
            (&argument.kind, &result.kind),
            (l::PlaceKind::Local(input), l::PlaceKind::Local(output))
                if self.methods.contains(&(*input, *output))
        )
    }
}

impl Plan {
    pub(crate) fn build(
        body: &l::StructuredBody,
        raw: &Value,
        records: &RecordContext<'_>,
    ) -> Result<Self> {
        let bound = raw["Structured"]["bound_body_regions"]
            .as_u64()
            .unwrap_or(0);
        let mut witness = Analyzer {
            body,
            raw,
            records,
            bound,
            plan: Self::default(),
        };
        witness.walk(&body.body)?;
        Ok(witness.plan)
    }
}

struct Analyzer<'a, 'source> {
    body: &'a l::StructuredBody,
    raw: &'a Value,
    records: &'a RecordContext<'source>,
    bound: u64,
    plan: Plan,
}

impl Analyzer<'_, '_> {
    fn walk(&mut self, block: &l::Block) -> Result<()> {
        for (index, statement) in block.statements.iter().enumerate() {
            match &statement.kind {
                l::StatementKind::Assign(dest, l::Rvalue::Ref(borrow))
                    if self.records.owned_text.is_string(borrow.place.ty.get()) =>
                {
                    self.loan(&block.statements, index, dest, borrow)?;
                }
                l::StatementKind::Switch(choice) => {
                    for branch in &choice.branches {
                        self.walk(branch)?;
                    }
                }
                l::StatementKind::Loop(child) => self.walk(child)?,
                _ => {}
            }
        }
        Ok(())
    }

    fn fresh_ref(&self, place: &l::Place, prefix: &[l::Statement]) -> Result<l::Id> {
        let l::PlaceKind::Local(id) = place.kind else {
            return Err("String view requires a fresh reference local".into());
        };
        let declaration = self
            .body
            .locals
            .locals
            .iter()
            .find(|local| local.index == id);
        if id <= self.body.locals.arg_count
            || !scoped(place.ty.get(), self.bound)
            || !declaration.is_some_and(|local| same_ref(local.ty.get(), place.ty.get()))
            || !prefix
                .iter()
                .rev()
                .find_map(|statement| match statement.kind {
                    l::StatementKind::StorageLive(index) if index == id => Some(true),
                    l::StatementKind::StorageDead(index) if index == id => Some(false),
                    _ => None,
                })
                .unwrap_or(false)
        {
            return Err("String view local type, storage or region mismatch".into());
        }
        Ok(id)
    }

    fn loan(
        &mut self,
        statements: &[l::Statement],
        index: usize,
        dest: &l::Place,
        borrow: &l::Borrow,
    ) -> Result<()> {
        let owner = owner(borrow, self.records)?;
        let receiver = self.fresh_ref(dest, &statements[..index])?;
        if owner == receiver
            || !matches!(shared_ref(dest.ty.get()), Some((_, adt)) if matches!(borrow.place.ty.get(), l::Type::Adt(source) if adt == source))
            || !matches!(index.checked_sub(1).and_then(|i| statements.get(i)).map(|s| &s.kind),
                Some(l::StatementKind::StorageLive(id)) if *id == receiver)
            || local_place_occurrences(self.raw, receiver) != 2
            || !self.plan.loans.insert(receiver)
        {
            return Err("String::as_str receiver escapes its adjacent shared loan".into());
        }
        let Some(l::Statement {
            kind: l::StatementKind::Call(call),
        }) = statements.get(index + 1)
        else {
            return Err("String loan must be immediately consumed by String::as_str".into());
        };
        if !self.records.owned_text.validate_as_str_call(call, true)?
            || !matches!(call.call.args.as_slice(), [l::Operand::Move(place)]
                if matches!(place.kind, l::PlaceKind::Local(id) if id == receiver)
                    && same_ref(place.ty.get(), dest.ty.get()))
        {
            return Err("String loan must be immediately consumed by String::as_str".into());
        }
        let l::Function::Regular(target) = &call.call.func;
        if !wire_views::body_region(&target.generics["regions"][0], self.bound) {
            return Err("String::as_str region out of scope".into());
        }
        let view = self.fresh_ref(&call.dest, &statements[..index])?;
        if view == receiver || view == owner {
            return Err("String::as_str result must be a distinct local".into());
        }
        self.check_window(statements, index + 2, owner, receiver, view, &call.dest)
    }

    fn check_window(
        &mut self,
        statements: &[l::Statement],
        start: usize,
        owner: l::Id,
        receiver: l::Id,
        view: l::Id,
        place: &l::Place,
    ) -> Result<()> {
        let mut views = vec![View::new(view, place)];
        let mut receiver_dead = false;
        let mut observed = false;
        for (offset, statement) in statements[start..].iter().enumerate() {
            match &statement.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if *id == owner =>
                {
                    return Err("String view outlives its source owner".into());
                }
                l::StatementKind::StorageDead(id) if *id == receiver && !receiver_dead => {
                    receiver_dead = true;
                }
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if *id == receiver =>
                {
                    return Err("String receiver storage was reused".into());
                }
                l::StatementKind::StorageLive(id) => {
                    if views.iter().any(|view| view.id == *id) {
                        return Err("String view storage was reused".into());
                    }
                }
                l::StatementKind::StorageDead(id) => {
                    if let Some(view) = views.iter_mut().find(|view| view.id == *id) {
                        if view.state == ViewState::Retired {
                            return Err("String view storage ended twice".into());
                        }
                        view.state = ViewState::Retired;
                    }
                }
                l::StatementKind::Borrowck(l::Borrowck::FakeRead(place)) if !observed => {
                    live_use(&mut views, place, 1)?;
                }
                l::StatementKind::Assign(dest, l::Rvalue::Ref(reborrow)) if !observed => {
                    let base = promoted_str::reborrow(reborrow)?;
                    live_use(&mut views, base, 2)?;
                    let alias = self.fresh_ref(dest, &statements[..start + offset])?;
                    if views.iter().any(|view| view.id == alias)
                        || alias == receiver
                        || alias == owner
                        || !matches!((shared_ref(dest.ty.get()),shared_ref(base.ty.get())),(Some((_,a)),Some((_,b))) if a == b)
                    {
                        return Err("String view reborrow does not preserve its source".into());
                    }
                    views.push(View::new(alias, dest));
                }
                l::StatementKind::Call(call)
                    if !observed
                        && self.records.owned_text.validate_from_str_call(call, true)? =>
                {
                    let [l::Operand::Move(input)] = call.call.args.as_slice() else {
                        return Err("String view requires one consuming String::from".into());
                    };
                    let l::Function::Regular(target) = &call.call.func;
                    if !matches!(call.dest.kind, l::PlaceKind::Local(id) if id != owner && id != receiver)
                        || !self.records.owned_text.is_string(call.dest.ty.get())
                        || !wire_views::body_region(&target.generics["regions"][0], self.bound)
                    {
                        return Err(
                            "String view consumer cannot replace its owner or escape".into()
                        );
                    }
                    live_use(&mut views, input, 1)?.state = ViewState::Moved;
                    observed = true;
                }
                l::StatementKind::Call(call) if !observed => {
                    let Some(method) = self.records.owned_text.validate_str_method(call, true)?
                    else {
                        return Err(
                            "String view must be consumed in its local readonly scope".into()
                        );
                    };
                    let l::Function::Regular(target) = &call.call.func;
                    let [l::Operand::Move(input)] = call.call.args.as_slice() else {
                        unreachable!("checked readonly String method")
                    };
                    let l::PlaceKind::Local(output) = call.dest.kind else {
                        unreachable!("checked local String method destination")
                    };
                    if output == owner
                        || output == receiver
                        || views.iter().any(|view| view.id == output)
                        || !wire_views::body_region(&target.generics["regions"][0], self.bound)
                    {
                        return Err(
                            "str method destination or region escapes its readonly scope".into(),
                        );
                    }
                    let argument = live_use(&mut views, input, 1)?;
                    argument.state = ViewState::Moved;
                    if !self.plan.methods.insert((argument.id, output)) {
                        return Err("duplicate scoped str method".into());
                    }
                    if method == Method::Trim {
                        let alias = self.fresh_ref(&call.dest, &statements[..start + offset])?;
                        views.push(View::new(alias, &call.dest));
                    } else {
                        observed = true;
                    }
                }
                _ => return Err("String view must be consumed in its local readonly scope".into()),
            }
            if receiver_dead && views.iter().all(|view| view.state == ViewState::Retired) {
                if views
                    .iter()
                    .any(|view| local_place_occurrences(self.raw, view.id) != view.occurrences)
                {
                    return Err("String view escapes its local scope".into());
                }
                return Ok(());
            }
        }
        Err("String view lacks explicit storage ends".into())
    }
}

#[derive(PartialEq, Eq)]
enum ViewState {
    Available,
    Moved,
    Retired,
}

struct View<'a> {
    id: l::Id,
    place: &'a l::Place,
    occurrences: usize,
    state: ViewState,
}

impl<'a> View<'a> {
    fn new(id: l::Id, place: &'a l::Place) -> Self {
        Self {
            id,
            place,
            occurrences: 1,
            state: ViewState::Available,
        }
    }
}

fn live_use<'a, 'src>(
    views: &'a mut [View<'src>],
    place: &l::Place,
    occurrences: usize,
) -> Result<&'a mut View<'src>> {
    let Some(view) = views.iter_mut().find(|view| {
        view.state == ViewState::Available
            && matches!(place.kind,l::PlaceKind::Local(local) if local == view.id)
            && same_ref(view.place.ty.get(), place.ty.get())
    }) else {
        return Err("String view use requires its matching live local".into());
    };
    view.occurrences += occurrences;
    Ok(view)
}
