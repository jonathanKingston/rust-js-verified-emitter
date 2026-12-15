//! One adjacent String::as_str reborrow, consumed once by a content-only
//! call. The Rust owner may be replaced after this last use even when
//! StorageDead for the carrier occurs later.
use super::super::prefix::Method;
use super::{Analyzer, Result, l, local_place_occurrences, promoted_str, same_ref};
use crate::scalar_core::text_calls;

impl Analyzer<'_, '_> {
    pub(super) fn single_consumer(
        &mut self,
        statements: &[l::Statement],
        start: usize,
        owner: l::Id,
        view: l::Id,
        carrier: &l::Place,
    ) -> Result<bool> {
        let Some(l::StatementKind::Assign(temp, l::Rvalue::Ref(b))) =
            statements.get(start).map(|s| &s.kind)
        else {
            return Ok(false);
        };
        let Ok(base) = promoted_str::reborrow(b) else {
            return Ok(false);
        };
        if !matches!(base.kind,l::PlaceKind::Local(id) if id==view)
            || !same_ref(base.ty.get(), carrier.ty.get())
            || local_place_occurrences(self.raw, view) != 3
        {
            return Ok(false);
        }
        let argument = self.fresh_ref(temp, &statements[..start])?;
        if argument == view || local_place_occurrences(self.raw, argument) != 2 {
            return Ok(false);
        }
        let protected = |id: l::Id| [owner, view, argument].contains(&id);
        for (i, s) in statements.iter().enumerate().skip(start + 1) {
            match &s.kind {
                l::StatementKind::StorageLive(id) | l::StatementKind::StorageDead(id)
                    if !protected(*id) => {}
                l::StatementKind::Assign(
                    l::Place {
                        kind: l::PlaceKind::Local(id),
                        ..
                    },
                    value,
                ) if !protected(*id) => match value {
                    l::Rvalue::Use(
                        l::Operand::Copy(
                            l::Place {
                                kind: l::PlaceKind::Local(n),
                                ..
                            },
                            _,
                        ),
                        _,
                    ) if !protected(*n) => {}
                    l::Rvalue::Ref(b)
                        if matches!(b.place.kind,l::PlaceKind::Local(n) if !protected(n))
                            || promoted_str::reborrow(b).is_ok_and(
                                |base| matches!(base.kind,l::PlaceKind::Local(n) if !protected(n)),
                            ) => {}
                    _ => return Ok(false),
                },
                l::StatementKind::Call(call) if matches!(call.dest.kind,l::PlaceKind::Local(id) if !protected(id)) =>
                {
                    let mut consumes = false;
                    for o in &call.call.args {
                        match o {
                            l::Operand::Move(p)
                                if matches!(p.kind,l::PlaceKind::Local(n) if n==argument)
                                    && same_ref(p.ty.get(), temp.ty.get()) =>
                            {
                                consumes = true
                            }
                            l::Operand::Move(p) | l::Operand::Copy(p, _) if matches!(p.kind,l::PlaceKind::Local(n) if !protected(n)) =>
                                {}
                            _ => return Ok(false),
                        }
                    }
                    if consumes {
                        let l::Function::Regular(f) = &call.call.func;
                        let l::FunctionKind::Fun(id) = f.kind;
                        // A checked readonly leaf consumes its final text
                        // input by value. No output can retain the view.
                        if self.records.owned_reader
                            && self
                                .records
                                .readonly_host_leaves
                                .get(&id)
                                .is_some_and(|leaf| leaf.checked_text_write())
                            && matches!(call.call.args.as_slice(), [_, _, l::Operand::Move(p)]
                                 if matches!(p.kind, l::PlaceKind::Local(n) if n == argument))
                        {
                            return Ok(true);
                        }
                        let text = &self.records.owned_text;
                        if let Some(Ok(target)) = text.patterns.get(&id) {
                            if target.method == Method::Prefix {
                                return self.owns_tail(call, &statements[i + 1..], owner);
                            }
                            return Ok(matches!(target.method, Method::Replace | Method::Add));
                        }
                        if text.patterns.is_empty()
                            || super::super::prefix::Plan::build(self.body, self.raw, self.records)?
                                .is_empty()
                        {
                            return Ok(false);
                        }
                        if text.validate_str_method(call, true)?
                            == Some(super::method::Method::IsEmpty)
                            && let l::PlaceKind::Local(out) = call.dest.kind
                        {
                            if !self.plan.methods.insert((argument, out)) {
                                return Err("duplicate scoped str method".into());
                            }
                            return Ok(true);
                        }
                        return Ok(
                            text_calls::call(call, self.records, true, Some(self.bound))?.is_some(),
                        );
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    // The None arm exits. On Some the only payload copy is immediately
    // copied into String::from, before any write or drop of the owner.
    fn owns_tail(
        &self,
        call: &l::CallStatement,
        rest: &[l::Statement],
        owner: l::Id,
    ) -> Result<bool> {
        let l::PlaceKind::Local(subject) = call.dest.kind else {
            return Ok(false);
        };
        let l::Type::Adt(a) = call.dest.ty.get() else {
            return Ok(false);
        };
        let mut steps = rest
            .iter()
            .map(|s| &s.kind)
            .skip_while(|k| matches!(k,l::StatementKind::StorageDead(id) if *id!=owner));
        let Some(l::StatementKind::Switch(s)) = steps.next() else {
            return Ok(false);
        };
        let (_, some) = crate::scalar_core::optional_records::optional_arms(s, a)?;
        if !s.branches[some].statements.is_empty()
            || local_place_occurrences(self.raw, subject) != 3
        {
            return Ok(false);
        }
        let mut current = subject;
        for projection in [true, false] {
            let (
                Some(l::StatementKind::StorageLive(id)),
                Some(l::StatementKind::Assign(p, l::Rvalue::Use(l::Operand::Copy(src, _), mode))),
            ) = (steps.next(), steps.next())
            else {
                return Ok(false);
            };
            let base = match &src.kind {
                l::PlaceKind::Projection(base, l::Projection::Field(Some(1), 0)) if projection => {
                    base.as_ref()
                }
                l::PlaceKind::Local(_) if !projection => src,
                _ => return Ok(false),
            };
            if !matches!(p.kind,l::PlaceKind::Local(n) if n==*id)
                || !matches!(base.kind,l::PlaceKind::Local(n) if n==current)
                || *id == owner
                || *id <= self.body.locals.arg_count
                || mode != "Yes"
                || !promoted_str::shared_ref(p.ty.get())
                || local_place_occurrences(self.raw, *id) != 2
            {
                return Ok(false);
            }
            current = *id;
        }
        let Some(l::StatementKind::Call(from)) = steps.next() else {
            return Ok(false);
        };
        Ok(self.records.owned_text.validate_from_str_call(from, true)?
            && matches!(from.call.args.as_slice(),[l::Operand::Move(p)] if matches!(p.kind,l::PlaceKind::Local(id) if id==current)))
    }
}
