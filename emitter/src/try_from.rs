//! Statically resolved TryFrom<u32> and Result<repr(u32) enum, ()>.
use super::*;
use crate::llbc::Untagged::Untagged as AstValue;

pub(super) const OK_TAG: Id = 0;
pub(super) const ERR_TAG: Id = 1;

impl Module {
    pub(super) fn is_result(&self, adt: &Adt) -> bool {
        self.std_type(adt, "core", "result", "Result")
    }

    /// `Result<T, E>` over owned values, as js-dom host results use. The
    /// `Result<fieldless enum, ()>` of `TryFrom<u32>` keeps its own lowering.
    pub(super) fn owned_result(&self, adt: &Adt) -> bool {
        self.is_result(adt)
            && self.result_enum(adt).is_err()
            && if self.bindings.owned_collections {
                self.owned_result_type(adt, 8).is_ok()
            } else {
                self.result_sides(adt).is_ok()
            }
    }

    pub(super) fn result_enum(&self, result: &Adt) -> Result<Adt> {
        let unsupported = "only Result<fieldless #[repr(u32)] enum, ()> is supported";
        let Some([success, failure]) = result.generics.get("types").map(Vec::as_slice) else {
            return Err(unsupported.into());
        };
        let AstValue(Type::Adt(success)) = decode(success)? else {
            return Err(unsupported.into());
        };
        let AstValue(failure): Untagged<Type> = decode(failure)?;
        if !self.is_result(result)
            || result.builtin.is_some()
            || result
                .generics
                .iter()
                .any(|(key, args)| key != "types" && !args.is_empty())
            || !failure.unit()
        {
            return Err(unsupported.into());
        }
        self.u32_variants(&success)?;
        Ok(success)
    }

    pub(super) fn is_enum_try_from(&self, decl: &Declaration) -> bool {
        let Some(source) = decl.src.get("TraitImpl") else {
            return false;
        };
        let Ok(source): Result<TraitMethodSource> = decode(source) else {
            return false;
        };
        let reference = source.trait_ref;
        let Some(trait_decl) = self.traits.get(&reference.id) else {
            return false;
        };
        if !decl.item_meta.is_local
            || decl.item_meta.is_extern
            || source.reuses_default
            || decl.item_meta.name.last().and_then(PathPart::ident) != Some("try_from")
            || trait_decl.item_meta.is_local
            || !matches!(trait_decl.item_meta.name.as_slice(), [root, module, item]
                if root.ident() == Some("core") && module.ident() == Some("convert")
                    && item.ident() == Some("TryFrom"))
            || reference
                .generics
                .iter()
                .any(|(key, args)| key != "types" && !args.is_empty())
            || decl.generics.values().any(|args| !args.is_empty())
        {
            return false;
        }
        let Ok(signature): Result<Signature> = decode(&decl.signature) else {
            return false;
        };
        let ([input], Type::Adt(result)) = (signature.inputs.as_slice(), signature.output.get())
        else {
            return false;
        };
        let Some([target, source, error]) = reference.generics.get("types").map(Vec::as_slice)
        else {
            return false;
        };
        matches!(
            (self.result_enum(result), decode(target), decode::<Untagged<Type>>(source),
                decode::<Untagged<Type>>(error)),
            (Ok(success), Ok(AstValue(Type::Adt(target))), Ok(AstValue(source)),
                Ok(AstValue(error))) if success == target
                    && source.unsigned("U32") && error.unit()
                    && input.get().unsigned("U32") && !signature.is_variadic
        )
    }
}

impl FunctionEmitter<'_> {
    pub(super) fn enum_result(
        &self,
        adt: &Adt,
        variant: Id,
        target: &Type,
        operands: &[Operand],
        values: &[String],
    ) -> Result<String> {
        let success = self.module.result_enum(adt)?;
        if let ([operand], [value], Type::Adt(target)) = (operands, values, target)
            && target == adt
        {
            match variant {
                OK_TAG if matches!(operand.ty(), Type::Adt(ty) if *ty == success) => {
                    return Ok(value.clone());
                }
                // Keep the evaluation of an operand forwarded from an earlier call.
                ERR_TAG if operand.ty().unit() => return Ok(format!("({value}, null)")),
                _ => {}
            }
        }
        Err("invalid Result constructor".into())
    }

    pub(super) fn owned_result_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        let (ok, err) = result_arms(switch, adt).ok_or("expected a two-arm Result match")?;
        let selector = self.place(place, false)?;
        let indent = "  ".repeat(depth);
        lines.push(format!(
            "{indent}if (Object.hasOwn({selector}, \"{}\")) {{",
            owned::OK_KEY
        ));
        self.block(ok, depth + 1, lines)?;
        lines.push(format!("{indent}}} else {{"));
        self.block(err, depth + 1, lines)?;
        lines.push(format!("{indent}}}"));
        Ok(())
    }

    pub(super) fn result_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        self.module.result_enum(adt)?;
        let (ok, err) = result_arms(switch, adt).ok_or("expected a two-arm Result match")?;
        let selector = self.place(place, false)?;
        let indent = "  ".repeat(depth);
        if statements(ok).next().is_none() {
            lines.push(format!("{indent}if ({selector} === null) {{"));
            self.block(err, depth + 1, lines)?;
        } else {
            lines.push(format!("{indent}if ({selector} !== null) {{"));
            self.block(ok, depth + 1, lines)?;
            lines.push(format!("{indent}}} else {{"));
            self.block(err, depth + 1, lines)?;
        }
        lines.push(format!("{indent}}}"));
        Ok(())
    }

    pub(super) fn fuse_try_from(
        &mut self,
        capture: &CallStatement,
        rest: &[Statement],
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<Option<usize>> {
        let (PlaceKind::Local(result), Type::Adt(layout)) =
            (&capture.dest.kind, capture.dest.ty.get())
        else {
            return Ok(None);
        };
        let [code] = capture.call.args.as_slice() else {
            return Ok(None);
        };
        if !code.ty().unsigned("U32")
            || !self.module.is_result(layout)
            || self.uses.get(result) != Some(&3)
        {
            return Ok(None);
        }
        let mut following = rest
            .iter()
            .enumerate()
            .filter(|(_, stmt)| !ignored(&stmt.kind));
        let Some((
            _,
            Statement {
                kind: StatementKind::Switch(check),
            },
        )) = following.next()
        else {
            return Ok(None);
        };
        let Some((
            _,
            Statement {
                kind: StatementKind::Assign(action, Rvalue::Use(Operand::Move(payload), _)),
            },
        )) = following.next()
        else {
            return Ok(None);
        };
        let Some((
            end,
            Statement {
                kind: StatementKind::Switch(dispatch),
            },
        )) = following.next()
        else {
            return Ok(None);
        };
        let Scrutinee::Discriminant(checked) = &check.data.scrutinee else {
            return Ok(None);
        };
        let Some((ok, err)) = result_arms(check, layout) else {
            return Ok(None);
        };
        let (
            PlaceKind::Local(action_local),
            PlaceKind::Projection(base, Projection::Field(Some(OK_TAG), 0)),
        ) = (&action.kind, &payload.kind)
        else {
            return Ok(None);
        };
        let Scrutinee::Discriminant(selected) = &dispatch.data.scrutinee else {
            return Ok(None);
        };
        if !local_of_type(checked, *result, layout)
            || !local_of_type(base, *result, layout)
            || self.uses.get(action_local) != Some(&2)
            || statements(ok).next().is_some()
            || !matches!(statements(err).last(), Some(StatementKind::Return))
        {
            return Ok(None);
        }

        let action_type = self.module.result_enum(layout)?;
        if !local_of_type(action, *action_local, &action_type)
            || !local_of_type(selected, *action_local, &action_type)
            || !matches!(payload.ty.get(), Type::Adt(ty) if *ty == action_type)
        {
            return Ok(None);
        }
        let llbc::Function::Regular(reference) = &capture.call.func;
        let FunctionKind::Fun(id) = reference.kind;
        let decl = lookup(&self.module.functions, id, "callee")?;
        if reference.generics.values().any(|args| !args.is_empty())
            || !self.module.is_enum_try_from(decl)
        {
            return Ok(None);
        }
        let signature: Signature = decode(&decl.signature)?;
        if !matches!(signature.output.get(), Type::Adt(ty) if ty == layout) {
            return Ok(None);
        }
        let variants = self.module.u32_variants(&action_type)?;
        if !identity_converter(decl, layout, &action_type, &variants)? {
            return Ok(None);
        }
        let labels = numeric_enum::enum_labels(dispatch, action_type.id, variants)?;
        let arms = labels
            .into_iter()
            .zip(&dispatch.branches)
            .chain([(vec!["default:".into()], err)]);
        self.switch_arms(&self.operand(code)?, arms, depth, lines)?;
        self.discarded.extend([*result, *action_local]);
        Ok(Some(end + 1))
    }
}

fn statements(block: &Block) -> impl DoubleEndedIterator<Item = &StatementKind> {
    block
        .statements
        .iter()
        .map(|stmt| &stmt.kind)
        .filter(|kind| !ignored(kind))
}

fn local_of_type(place: &Place, local: Id, layout: &Adt) -> bool {
    matches!(place.kind, PlaceKind::Local(id) if id == local)
        && matches!(place.ty.get(), Type::Adt(ty) if ty == layout)
}

fn result_arms<'a>(switch: &'a Switch, layout: &Adt) -> Option<(&'a Block, &'a Block)> {
    let [_, _] = switch.branches.as_slice() else {
        return None;
    };
    let mut indices = [None, None];
    for (label, index) in &switch.data.branches {
        let label = label.get();
        let ConstantKind::Discriminant(adt, variant) = &label.kind else {
            return None;
        };
        if adt != layout
            || !matches!(
                label.ty.get(),
                Type::Scalar(Scalar::Integer(IntegerType::Signed(_)))
            )
            || indices.get_mut(*variant)?.replace(*index).is_some()
        {
            return None;
        }
    }
    let (ok, err) = match (indices, switch.data.fallback) {
        ([Some(ok), Some(err)], None)
        | ([Some(ok), None], Some(err))
        | ([None, Some(err)], Some(ok))
            if ok != err =>
        {
            (ok, err)
        }
        _ => return None,
    };
    Some((switch.branches.get(ok)?, switch.branches.get(err)?))
}

// Charon may share the return of one arm with the tail of the block.
// Every reachable arm must be just a payload constructor and Result return.
fn identity_converter(
    decl: &Declaration,
    result: &Adt,
    action: &Adt,
    variants: &BTreeMap<Id, u32>,
) -> Result<bool> {
    let Body::Structured(body) = decode(&decl.body)? else {
        return Ok(false);
    };
    let mut body_statements = statements(&body.body);
    let Some(StatementKind::Switch(decode)) = body_statements.next() else {
        return Ok(false);
    };
    let Scrutinee::Value(input) = &decode.data.scrutinee else {
        return Ok(false);
    };
    if body.locals.arg_count != 1
        || !operand_reads(input, 1)
        || !input.ty().unsigned("U32")
        || decode.data.branches.len() != variants.len()
        || decode.branches.len() != variants.len() + 1
    {
        return Ok(false);
    }
    let Some(fallback) = decode.data.fallback else {
        return Ok(false);
    };
    let Some(default) = decode.branches.get(fallback) else {
        return Ok(false);
    };
    let tail: Vec<_> = body_statements.collect();
    if !matches!(returned_payload(default, &tail, result, ERR_TAG),
        Some((unit, None)) if unit.builtin.as_deref() == Some("Tuple")
            && unit.generics.values().all(Vec::is_empty))
    {
        return Ok(false);
    }
    let mut seen = BTreeSet::new();
    Ok(decode.data.branches.iter().all(|(label, index)| {
        let Some(arm) = decode.branches.get(*index) else {
            return false;
        };
        let label = label.get();
        let ConstantKind::Integer(IntegerConstant::Unsigned(width, value)) = &label.kind else {
            return false;
        };
        let Some((adt, Some(variant))) = returned_payload(arm, &tail, result, OK_TAG) else {
            return false;
        };
        *index != fallback
            && adt == action
            && label.ty.get().unsigned("U32")
            && width == "U32"
            && variants
                .get(&variant)
                .is_some_and(|tag| value.parse::<u32>() == Ok(*tag))
            && seen.insert(variant)
    }))
}

fn returned_payload<'a>(
    arm: &'a Block,
    tail: &[&'a StatementKind],
    result: &Adt,
    tag: Id,
) -> Option<(&'a Adt, Option<Id>)> {
    let arm: Vec<_> = statements(arm).collect();
    let body = if arm.is_empty() { tail } else { &arm };
    let [
        StatementKind::Assign(
            temp,
            Rvalue::Aggregate(Aggregate::Adt(payload, payload_variant, None), fields),
        ),
        StatementKind::Assign(
            dest,
            Rvalue::Aggregate(Aggregate::Adt(adt, Some(variant), None), fields_of_result),
        ),
        StatementKind::Return,
    ] = body
    else {
        return None;
    };
    let (PlaceKind::Local(local), [Operand::Move(value)]) =
        (&temp.kind, fields_of_result.as_slice())
    else {
        return None;
    };
    if *local < 2
        || !local_of_type(temp, *local, payload)
        || !local_of_type(value, *local, payload)
        || !local_of_type(dest, 0, result)
        || adt != result
        || *variant != tag
        || !fields.is_empty()
    {
        return None;
    }
    Some((payload, *payload_variant))
}
