//! One adjacent String::as_str reborrow, consumed once by a content-only
//! call. The Rust owner may be replaced after this last use even when
//! StorageDead for the carrier occurs later.
use super::super::prefix::Method;
use super::{Analyzer, Result, l, local_place_occurrences, promoted_str, same_ref};
use crate::scalar_core::text_calls;

impl Analyzer<'_, '_> {
    pub(super) fn single_consumer(
        &self,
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
        for s in &statements[start + 1..] {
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
                        let text = &self.records.owned_text;
                        if let Some(Ok(target)) = text.patterns.get(&id) {
                            return Ok(matches!(target.method, Method::Replace | Method::Add));
                        }
                        return Ok(text.patterns.values().any(Result::is_ok)
                            && text_calls::call(call, self.records, true, Some(self.bound))?
                                .is_some());
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(false)
    }
}
