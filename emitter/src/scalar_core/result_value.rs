//! Lower exact Rust Result constructors and exhaustive discriminant matches.
use super::{Lower, RecordContext, Result, c, l, optional_records::Payload};

pub(super) fn arm(tag: l::Id) -> Result<c::ResultArm> {
    match tag {
        0 => Ok(c::ResultArm::Ok),
        1 => Ok(c::ResultArm::Err),
        _ => Err("unknown Rust Result discriminant".into()),
    }
}

impl RecordContext<'_> {
    pub(crate) fn is_result(&self, adt: &l::Adt) -> bool {
        self.result_declaration
            .is_some_and(|decl| decl.def_id == adt.id)
    }

    pub(crate) fn result_payloads(
        &self,
        adt: &l::Adt,
    ) -> Result<Option<[l::Untagged<l::Type>; 2]>> {
        let Some(decl) = self.result_declaration.filter(|decl| decl.def_id == adt.id) else {
            return Ok(None);
        };
        l::result_schema::payloads(decl, adt)
    }

    pub(super) fn result_type(&self, adt: &l::Adt) -> Result<Option<c::ResultType>> {
        let Some([ok, err]) = self.result_payloads(adt)? else {
            return Ok(None);
        };
        let shape = |ty: &l::Type| match self.ty(ty)? {
            c::Type::Option(c::OptionPayload::OptionalString) => {
                Err("nested Option is not a Result payload".to_owned())
            }
            // Adding a scalar Option carrier gives no new Result authority.
            c::Type::F64 | c::Type::Option(c::OptionPayload::F64) => {
                Err("Result payload is outside the checked value types".to_owned())
            }
            c::Type::Option(payload) if payload != c::OptionPayload::Str => {
                Ok(c::ResultPayload::Optional(payload))
            }
            c::Type::OptionalRecord(record) => Ok(c::ResultPayload::OptionalRecord(record)),
            c::Type::Str => Err("Result refuses borrowed payloads".to_owned()),
            ty => c::OptionPayload::of(ty)
                .map(c::ResultPayload::Value)
                .ok_or_else(|| "Result payload is outside the checked value types".to_owned()),
        };
        Ok(Some(c::ResultType::new(
            shape(ok.get())?,
            shape(err.get())?,
        )))
    }
}

pub(super) struct Match<'a> {
    pub(super) subject: &'a l::Place,
    pub(super) subject_local: l::Id,
    pub(super) ok: SelectedArm<'a>,
    pub(super) err: SelectedArm<'a>,
}

pub(super) struct SelectedArm<'a> {
    pub(super) statements: Vec<&'a l::Statement>,
    pub(super) payload: Payload,
    pub(super) uses_suffix: bool,
}

impl Lower<'_> {
    pub(super) fn take_result_option(
        &mut self,
        destination: &l::Place,
        value: &l::Rvalue,
        env: &mut super::Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        let l::Rvalue::Aggregate(l::Aggregate::Adt(result, Some(tag), None), operands) = value
        else {
            return Ok(false);
        };
        let Some(layout) = self.records.result_type(result)? else {
            return Ok(false);
        };
        let arm = arm(*tag)?;
        let payload_type = layout.payload(arm);
        if !matches!(payload_type, c::Type::OptionalRecord(_)) {
            return Ok(false);
        }
        let [l::Operand::Move(place)] = operands.as_slice() else {
            return Err("Result construction requires an owned local Option record move".into());
        };
        let l::PlaceKind::Local(source) = place.kind else {
            return Err("Result construction requires an owned local Option record move".into());
        };
        let payloads = self
            .records
            .result_payloads(result)?
            .ok_or("missing Result payloads")?;
        if !matches!((place.ty.get(), payloads[*tag].get()),
            (l::Type::Adt(actual), l::Type::Adt(expected)) if actual == expected)
            || !matches!(destination.ty.get(), l::Type::Adt(adt) if adt == result)
        {
            return Err("Result option move has the wrong nominal source or destination".into());
        }
        let (payload, ty) = self.read_place(place, env, out)?;
        if ty != payload_type {
            return Err("Result option move has the wrong Core payload type".into());
        }
        if !self.type_only {
            env.remove(&source);
        }
        let result = self.push(
            c::Operation::Result {
                layout,
                arm,
                payload,
            },
            out,
        );
        self.write_place(destination, result, c::Type::Result(layout), env, out)?;
        Ok(true)
    }

    pub(super) fn result_match<'a>(
        &self,
        switch: &'a l::Switch,
        suffix: &[&'a l::Statement],
    ) -> Result<Option<Match<'a>>> {
        let l::Scrutinee::Discriminant(subject) = &switch.data.scrutinee else {
            return Ok(None);
        };
        let l::Type::Adt(adt) = subject.ty.get() else {
            return Ok(None);
        };
        let Some(layout) = self.records.result_type(adt)? else {
            return Ok(None);
        };
        let l::PlaceKind::Local(subject_local) = subject.kind else {
            return Err("Result match requires a direct local".into());
        };
        if self.locate(subject)?.2 != c::Type::Result(layout) {
            return Err("Result match subject type mismatch".into());
        }
        let refusal = "Result match requires both exact nominal tags and distinct branches";
        if switch.branches.len() != 2
            || switch.data.branches.len() != 2
            || switch.data.fallback.is_some()
        {
            return Err(refusal.into());
        }
        let mut branches = [None, None];
        for (constant, branch) in &switch.data.branches {
            let constant = constant.get();
            let l::ConstantKind::Discriminant(tagged, tag) = &constant.kind else {
                return Err(refusal.into());
            };
            if tagged != adt
                || *tag >= 2
                || *branch >= 2
                || !matches!(constant.ty.get(), l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(width))) if width == "Isize")
                || branches[*tag].replace(*branch).is_some()
            {
                return Err(refusal.into());
            }
        }
        let [Some(ok), Some(err)] = branches else {
            return Err(refusal.into());
        };
        if ok == err {
            return Err(refusal.into());
        }
        Ok(Some(Match {
            subject,
            subject_local,
            ok: self.result_binding(
                &switch.branches[ok],
                suffix,
                subject_local,
                adt,
                0,
                layout.payload(c::ResultArm::Ok),
            )?,
            err: self.result_binding(
                &switch.branches[err],
                suffix,
                subject_local,
                adt,
                1,
                layout.payload(c::ResultArm::Err),
            )?,
        }))
    }

    fn result_binding<'a>(
        &self,
        block: &'a l::Block,
        suffix: &[&'a l::Statement],
        subject: l::Id,
        nominal: &l::Adt,
        tag: l::Id,
        ty: c::Type,
    ) -> Result<SelectedArm<'a>> {
        // Charon can leave one arm empty and put its first payload binding
        // after the switch. The other arm can return before that shared tail.
        let uses_suffix = !block.statements.iter().any(|statement| {
            matches!(
                statement.kind,
                l::StatementKind::Return | l::StatementKind::Panic(_)
            )
        });
        let mut statements: Vec<_> = block.statements.iter().collect();
        if uses_suffix {
            statements.extend_from_slice(suffix);
        }
        if let [
            l::Statement {
                kind: l::StatementKind::StorageLive(destination),
            },
            l::Statement {
                kind: l::StatementKind::Assign(to, l::Rvalue::Use(value, mode)),
            },
            rest @ ..,
        ] = statements.as_slice()
        {
            let place = match value {
                l::Operand::Move(place) => Some(place),
                l::Operand::Copy(place, _) if matches!(ty, c::Type::Bool | c::Type::UInt(_)) => {
                    Some(place)
                }
                _ => None,
            };
            if let Some(
                place @ l::Place {
                    kind: l::PlaceKind::Projection(base, l::Projection::Field(Some(variant), 0)),
                    ..
                },
            ) = place
                && matches!(base.kind, l::PlaceKind::Local(id) if id == subject)
            {
                if *variant != tag
                    || !matches!(base.ty.get(), l::Type::Adt(actual) if actual == nominal)
                    || !matches!(to.kind, l::PlaceKind::Local(id) if id == *destination && id != 0 && id != subject)
                    || mode != "Yes"
                    || self.locate(to)?.2 != ty
                    || self.records.ty(place.ty.get())? != ty
                {
                    return Err(
                        "Result branch payload has the wrong variant, source, or type".into(),
                    );
                }
                return Ok(SelectedArm {
                    statements: rest.to_vec(),
                    payload: Payload {
                        local: Some(*destination),
                        ty,
                    },
                    uses_suffix,
                });
            }
        }
        // An ignored payload still occupies its edge parameter. Any later use
        // of the consumed Result is refused by the ordinary local lookup.
        Ok(SelectedArm {
            statements,
            payload: Payload { local: None, ty },
            uses_suffix,
        })
    }
}
