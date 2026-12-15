//! A closed private product can own a fresh vector of string-bearing
//! rows. Bind each move and each conditional release to its exact source
//! site. The only loan across a constructor is the pending push receiver.
use super::{
    Result,
    bounded_map::observations::Append,
    l,
    push_intrinsic::{body_region, check_borrow, same_loan, same_type},
    returned::Returned,
};
use crate::scalar_core::{
    RecordContext, c,
    optional_drops::check_cleanup_termination,
    promoted_str,
    wire_drop::{self, Releases},
};
use l::StatementKind as S;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
const FLOW: &str = "private Vec product requires fresh local rows and linear transfers";
const CLEAN: &str = "private Vec product requires exact conditional releases and unwind";

pub(in crate::scalar_core) struct Bound<'a> {
    pub sequence: Returned<'a>,
    pub moves: Vec<&'a l::Operand>,
    pub drops: Vec<&'a l::Statement>,
}

fn live(s: &l::Statement) -> Result<l::Id> {
    match s.kind {
        S::StorageLive(id) => Ok(id),
        _ => Err(FLOW.into()),
    }
}
fn retired(steps: &[l::Statement], ids: &[l::Id]) -> bool {
    ids.len() == steps.len()
        && steps
            .iter()
            .zip(ids)
            .all(|(s, id)| matches!(s.kind,S::StorageDead(k) if k==*id))
}

struct Frame<'a, 's> {
    records: &'a RecordContext<'s>,
    types: BTreeMap<l::Id, &'a l::Type>,
    bound: u64,
    retired: Vec<l::Id>,
    releases: Releases,
    string_glue: l::Id,
}
impl Frame<'_, '_> {
    fn place(&self, p: &l::Place, id: l::Id) -> Result<()> {
        let ty = *self.types.get(&id).ok_or(FLOW)?;
        let same = match (ty, p.ty.get()) {
            (l::Type::Ref(r, a, m), l::Type::Ref(s, b, n)) => {
                r == s
                    && m == n
                    && body_region(r).is_some_and(|i| i < self.bound)
                    && same_type(a.get(), b.get())
            }
            _ => same_type(ty, p.ty.get()),
        };
        if !same || !matches!(p.kind,l::PlaceKind::Local(k) if k==id) {
            return Err(FLOW.into());
        }
        Ok(())
    }

    fn glue<'b>(&self, s: &'b l::Statement, id: l::Id) -> Result<&'b Value> {
        let S::Drop {
            place,
            fn_ptr,
            kind,
            on_unwind,
        } = &s.kind
        else {
            return Err(CLEAN.into());
        };
        self.place(place, id)?;
        let l::Type::Adt(adt) = place.ty.get() else {
            return Err(CLEAN.into());
        };
        if self.records.owned_text.is_string(place.ty.get()) {
            wire_drop::check_pointer(
                fn_ptr,
                kind,
                "Conditional",
                self.string_glue,
                json!([]),
                self.bound,
            )?;
        } else if self
            .records
            .vectors
            .validate_drop_metadata(place, fn_ptr, kind)?
        {
            if body_region(&fn_ptr["generics"]["regions"][0]).is_none_or(|v| v >= self.bound) {
                return Err(CLEAN.into());
            }
        } else if !self.releases.accepts(adt, fn_ptr, kind, self.bound)? {
            return Err(CLEAN.into());
        }
        Ok(on_unwind)
    }
    fn unwind(&self, block: &l::Block, expected: &[l::Id]) -> Result<()> {
        let Some((end, prefix)) = block.statements.split_last() else {
            return Err(CLEAN.into());
        };
        let Some((drops, dead)) = prefix.split_at_checked(expected.len()) else {
            return Err(CLEAN.into());
        };
        if !matches!(end.kind, S::UnwindResume) || !retired(dead, &self.retired) {
            return Err(CLEAN.into());
        }
        for (step, &id) in drops.iter().zip(expected) {
            let cleanup = self.glue(step, id)?;
            check_cleanup_termination(
                cleanup,
                &self.types,
                self.records.vectors.panic_in_cleanup.ok_or(CLEAN)?,
            )?;
            let stmts = cleanup["statements"].as_array().ok_or(CLEAN)?;
            if stmts.len() != self.retired.len() + 1
                || !self
                    .retired
                    .iter()
                    .zip(stmts)
                    .all(|(id, s)| s["kind"] == json!({"StorageDead":id}))
            {
                return Err(CLEAN.into());
            }
        }
        Ok(())
    }
    fn release(&self, s: &l::Statement, id: l::Id, expected: &[l::Id]) -> Result<()> {
        let block = serde_json::from_value(self.glue(s, id)?.clone()).map_err(|_| CLEAN)?;
        self.unwind(&block, expected)
    }
    fn call_region(&self, call: &l::CallStatement) -> Result<()> {
        let l::Function::Regular(target) = &call.call.func;
        if body_region(&target.generics["regions"][0]).is_none_or(|v| v >= self.bound) {
            return Err(FLOW.into());
        }
        Ok(())
    }

    // Exactly one owned move into a product. Other components must be
    // scalar literals. Normal aggregate lowering checks their values.
    fn aggregate<'b>(
        &self,
        s: &'b l::Statement,
        dest: l::Id,
        nominal: l::Id,
        source: l::Id,
        field: Option<usize>,
    ) -> Result<&'b l::Operand> {
        let S::Assign(p, l::Rvalue::Aggregate(l::Aggregate::Adt(adt, None, None), args)) = &s.kind
        else {
            return Err(FLOW.into());
        };
        self.place(p, dest)?;
        if adt.id != nominal
            || !matches!(p.ty.get(),l::Type::Adt(t) if t==adt)
            || self.releases.field(nominal, args.len()).is_some()
        {
            return Err(FLOW.into());
        }
        let mut moved = None;
        for (i, o) in args.iter().enumerate() {
            let ty = self.releases.field(nominal, i).ok_or(FLOW)?;
            match o {
                l::Operand::Move(v)
                    if field.is_none_or(|f| f == i)
                        && same_type(v.ty.get(), ty)
                        && moved.is_none() =>
                {
                    self.place(v, source)?;
                    moved = Some(o);
                }
                l::Operand::Const(v)
                    if (ty.unsigned("U32") || matches!(ty, l::Type::Scalar(l::Scalar::Bool)))
                        && same_type(v.get().ty.get(), ty) => {}
                _ => return Err(FLOW.into()),
            }
        }
        moved.ok_or_else(|| FLOW.into())
    }
}

pub(in crate::scalar_core) fn bind<'b>(
    body: &'b l::StructuredBody,
    raw: &Value,
    records: &RecordContext<'_>,
    shape: (l::Id, usize, l::Id),
) -> Result<Bound<'b>> {
    let (product, field, element) = shape;
    let source = records.pattern_source.ok_or(FLOW)?;
    let [start, allocate, constructor, read, rest @ .., end] = body.body.statements.as_slice()
    else {
        return Err(FLOW.into());
    };
    let owner = live(allocate)?;
    let (S::Call(new), S::Borrowck(l::Borrowck::FakeRead(first))) = (&constructor.kind, &read.kind)
    else {
        return Err(FLOW.into());
    };
    if body.locals.arg_count != 0
        || live(start)? != 0
        || !matches!(end.kind, S::Return)
        || !records.vectors.validate_new_call(new, true)?
    {
        return Err(FLOW.into());
    }
    let mut seen = BTreeSet::new();
    let types: BTreeMap<_, _> = body
        .locals
        .locals
        .iter()
        .map(|l| (l.index, l.ty.get()))
        .collect();
    for step in &body.body.statements {
        if let S::StorageLive(id) = step.kind
            && (!types.contains_key(&id) || !seen.insert(id))
        {
            return Err(FLOW.into());
        }
    }
    if seen.len() != body.locals.locals.len() {
        return Err(FLOW.into());
    }
    let Some(row_ty) = records.vectors.element(new.dest.ty.get())? else {
        return Err(FLOW.into());
    };
    if !matches!(row_ty.get(),l::Type::Adt(adt) if adt.id==element) {
        return Err(FLOW.into());
    }
    let l::Type::Adt(root) = types[&0] else {
        return Err(FLOW.into());
    };
    if root.id != product {
        return Err(FLOW.into());
    }
    Releases::check_closed_product(source, records, root)?;
    let mut rows = vec![];
    let mut tail = rest;
    // A reservation encloses one promoted str, String::from, a row
    // aggregate and its conditional text drop, followed by push.
    while matches!(
        tail.get(2).map(|s| &s.kind),
        Some(S::Assign(_, l::Rvalue::Ref(_)))
    ) {
        let Some((row, remaining)) = tail.split_at_checked(15) else {
            return Err(FLOW.into());
        };
        rows.push(row);
        tail = remaining;
    }
    if rows.is_empty() || rows.len() > c::VECTOR_APPEND_MAX_LENGTH as usize {
        return Err(FLOW.into());
    }
    let frame = Frame {
        records,
        types,
        bound: raw["Structured"]["bound_body_regions"]
            .as_u64()
            .ok_or(FLOW)?,
        retired: rows
            .iter()
            .rev()
            .map(|r| live(&r[5]))
            .collect::<Result<_>>()?,
        releases: Releases::identify_records(source, records, &BTreeSet::from([product, element])),
        string_glue: records.owned_text.standard_destructor(source)?,
    };
    frame.place(&new.dest, owner)?;
    frame.place(first, owner)?;
    frame.unwind(&new.on_unwind, &[])?;
    let mut bound = Bound {
        sequence: Returned {
            owner,
            appends: vec![],
            calls: vec![new],
        },
        moves: vec![],
        drops: vec![],
    };
    for steps in rows {
        let [
            unit_live,
            loan_live,
            reservation,
            row_live,
            text_live,
            ref_live,
            promote,
            convert,
            aggregate,
            release,
            text_dead,
            activation,
            dead @ ..,
        ] = steps
        else {
            return Err(FLOW.into());
        };
        let unit = live(unit_live)?;
        let loan = live(loan_live)?;
        let row = live(row_live)?;
        let text = live(text_live)?;
        let reference = live(ref_live)?;
        let (
            S::Assign(slot, l::Rvalue::Ref(receiver)),
            S::Assign(view, l::Rvalue::Ref(literal)),
            S::Call(from),
            S::Call(push),
        ) = (
            &reservation.kind,
            &promote.kind,
            &convert.kind,
            &activation.kind,
        )
        else {
            return Err(FLOW.into());
        };
        let [l::Operand::Move(view_arg)] = from.call.args.as_slice() else {
            return Err(FLOW.into());
        };
        let [l::Operand::Move(loan_arg), l::Operand::Move(item)] = push.call.args.as_slice() else {
            return Err(FLOW.into());
        };
        for (p, id) in [
            (slot, loan),
            (&receiver.place, owner),
            (view, reference),
            (view_arg, reference),
            (&from.dest, text),
            (&push.dest, unit),
            (loan_arg, loan),
            (item, row),
        ] {
            frame.place(p, id)?;
        }
        if !matches!(slot.ty.get(),l::Type::Ref(_,target,l::Mutability::Mut) if same_type(target.get(),new.dest.ty.get()))
            || !same_loan(slot.ty.get(), loan_arg.ty.get())
            || !matches!(view.ty.get(),l::Type::Ref(_,target,l::Mutability::Shared) if records.owned_text.canonical_str(target.get()) && same_type(target.get(),literal.place.ty.get()))
            || !records.owned_text.is_string(from.dest.ty.get())
            || !records.owned_text.validate_from_str_call(from, true)?
            || !records.vectors.validate_push_call(push)?
            || !same_type(item.ty.get(), row_ty.get())
            || !retired(std::slice::from_ref(text_dead), &[text])
            || !retired(dead, &[row, loan, unit])
        {
            return Err(FLOW.into());
        }
        promoted_str::literal(literal, records)?;
        frame.call_region(from)?;
        frame.call_region(push)?;
        check_borrow(receiver, push.dest.ty.get())?;
        frame.unwind(&from.on_unwind, &[owner])?;
        bound
            .moves
            .push(frame.aggregate(aggregate, row, element, text, None)?);
        frame.release(release, text, &[row, owner])?;
        frame.unwind(&push.on_unwind, &[row, owner])?;
        bound.drops.push(release);
        bound.sequence.calls.extend([from, push]);
        bound.sequence.appends.push(Append {
            reservation,
            loan,
            receiver,
            call: push,
        });
    }
    let [
        temp_live,
        transfer,
        result,
        drop_temp,
        temp_dead,
        drop_owner,
        owner_dead,
        retire @ ..,
    ] = tail
    else {
        return Err(FLOW.into());
    };
    let temp = live(temp_live)?;
    let S::Assign(dest, l::Rvalue::Use(operand @ l::Operand::Move(p), mode)) = &transfer.kind
    else {
        return Err(FLOW.into());
    };
    frame.place(dest, temp)?;
    frame.place(p, owner)?;
    if mode != "Yes"
        || !same_type(dest.ty.get(), new.dest.ty.get())
        || !retired(std::slice::from_ref(temp_dead), &[temp])
        || !retired(std::slice::from_ref(owner_dead), &[owner])
        || !retired(retire, &frame.retired)
    {
        return Err(FLOW.into());
    }
    bound.moves.push(operand);
    bound
        .moves
        .push(frame.aggregate(result, 0, product, temp, Some(field))?);
    frame.release(drop_temp, temp, &[owner])?;
    frame.release(drop_owner, owner, &[])?;
    bound.drops.extend([drop_temp, drop_owner]);
    Ok(bound)
}
