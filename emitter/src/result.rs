//! General `Result<T, E>` in the default emitter, and the `?` operator.
//!
//! Results keep the `{ ok: T } | { err: E }` layout of host results. `?`
//! needs no conversion: `Try::branch` returns its argument, because
//! `ControlFlow<Result<!, E>, T>` shares the layout (`Continue(t)` is
//! `{ ok: t }`, `Break(residual)` is the `{ err: e }` residual itself), and
//! `FromResidual` through the identity `From` returns the residual. The
//! semantics are checked in `proof/LlbcResult.lean`.
use super::*;
use payload_enum::Payload;

/// One side of a default-mode `Result`.
#[derive(PartialEq, Eq)]
pub(super) enum Side {
    Unit,
    /// `!`, the success type of a `?` residual.
    Never,
    Value(Payload),
}

const CONTINUE: Id = 0;
const BREAK: Id = 1;

fn never(value: &Value) -> bool {
    value == &serde_json::json!({ "Untagged": "Never" })
}

impl Module {
    pub(super) fn result_sides(&self, adt: &Adt) -> Result<(Side, Side)> {
        self.result_sides_at(adt, 8)
    }

    pub(super) fn result_sides_at(&self, adt: &Adt, depth: usize) -> Result<(Side, Side)> {
        let unsupported = "Result sides must be (), u32, bool, records or enums";
        let Some([ok, err]) = adt.generics.get("types").map(Vec::as_slice) else {
            return Err("expected Result<T, E>".into());
        };
        if !self.is_result(adt)
            || adt.builtin.is_some()
            || adt
                .generics
                .iter()
                .any(|(key, args)| key != "types" && !args.is_empty())
        {
            return Err(unsupported.into());
        }
        let side = |value: &Value, residual: bool| -> Result<Side> {
            if residual && never(value) {
                return Ok(Side::Never);
            }
            let ty: Untagged<Type> = decode(value)?;
            if ty.get().unit() {
                return Ok(Side::Unit);
            }
            self.payload(ty.get(), depth)
                .map(Side::Value)
                .map_err(|_| unsupported.into())
        };
        Ok((side(ok, true)?, side(err, false)?))
    }

    pub(super) fn side_typescript(&self, side: &Side) -> Result<String> {
        match side {
            Side::Unit => Ok("undefined".into()),
            Side::Never => Err("a residual cannot cross the public boundary".into()),
            Side::Value(payload) => self.payload_typescript(payload),
        }
    }

    pub(super) fn result_typescript(&self, adt: &Adt) -> Result<String> {
        let (ok, err) = self.result_sides(adt)?;
        Ok(format!(
            "{{ {}: {} }} | {{ {}: {} }}",
            owned::OK_KEY,
            self.side_typescript(&ok)?,
            owned::ERR_KEY,
            self.side_typescript(&err)?
        ))
    }

    /// `ControlFlow<Result<!, E>, T>`, the value `?` matches on.
    pub(super) fn try_flow(&self, adt: &Adt) -> bool {
        let Some(decl) = self.records.get(&adt.id) else {
            return false;
        };
        let Some([residual, _]) = adt.generics.get("types").map(Vec::as_slice) else {
            return false;
        };
        let variants = decl.kind.get("Enum").and_then(Value::as_array);
        let names = variants.map(|variants| {
            variants
                .iter()
                .map(|variant| variant.get("name").and_then(Value::as_str))
                .collect::<Vec<_>>()
        });
        !decl.item_meta.is_local
            && adt.builtin.is_none()
            && matches!(decl.item_meta.name.as_slice(), [root, ops, module, item]
                if root.ident() == Some("core") && ops.ident() == Some("ops")
                    && module.ident() == Some("control_flow")
                    && item.ident() == Some("ControlFlow"))
            && names == Some(vec![Some("Continue"), Some("Break")])
            && matches!(decode::<Untagged<Type>>(residual), Ok(Untagged::Untagged(Type::Adt(result)))
                if self.owned_result(&result)
                    && matches!(self.result_sides(&result), Ok((Side::Never, _))))
    }
}

impl FunctionEmitter<'_> {
    /// `(flow as Continue)._0` is the success payload and
    /// `(flow as Break)._0` is the residual, which is the flow value itself.
    pub(super) fn flow_field(&self, base: &Place, variant: Id) -> Result<String> {
        let flow = self.place(base, false)?;
        match variant {
            CONTINUE => Ok(format!("{flow}.{}", owned::OK_KEY)),
            BREAK => Ok(flow),
            _ => Err("invalid ControlFlow variant".into()),
        }
    }

    pub(super) fn flow_switch(
        &mut self,
        switch: &Switch,
        place: &Place,
        adt: &Adt,
        depth: usize,
        lines: &mut Vec<String>,
    ) -> Result<()> {
        // Continue and Break carry the Ok and Err variant ids.
        self.owned_result_switch(switch, place, adt, depth, lines)
    }

    /// `Try::branch` and `FromResidual::from_residual` on `Result`.
    pub(super) fn try_call(
        &self,
        meta: &ItemMeta,
        name: &str,
        call: &Call,
        args: &[String],
        destination: &Type,
    ) -> Result<Option<String>> {
        let [root, module, PathPart::Other(_), _] = meta.name.as_slice() else {
            return Ok(None);
        };
        if root.ident() != Some("core") || module.ident() != Some("result") {
            return Ok(None);
        }
        let ([operand], [value]) = (call.args.as_slice(), args) else {
            return Ok(None);
        };
        let llbc::Function::Regular(reference) = &call.func;
        let (Type::Adt(input), Type::Adt(output)) = (operand.ty(), destination) else {
            return Ok(None);
        };
        match name {
            "branch"
                if self.module.owned_result(input)
                    && self.module.try_flow(output)
                    && same_types(&input.generics, &output.generics, [(0, 1)])
                    && same_types(&reference.generics, &input.generics, [(0, 0), (1, 1)]) =>
            {
                Ok(Some(value.clone()))
            }
            "from_residual"
                if self.module.owned_result(input)
                    && self.module.owned_result(output)
                    && matches!(self.module.result_sides(input), Ok((Side::Never, _)))
                    && same_types(&reference.generics, &output.generics, [(0, 0), (2, 1)])
                    && same_types(&reference.generics, &input.generics, [(1, 1)]) =>
            {
                match self.error_conversion(&reference.generics)? {
                    Conversion::Identity
                        if same_types(&input.generics, &output.generics, [(1, 1)]) =>
                    {
                        Ok(Some(value.clone()))
                    }
                    Conversion::Local(function) => Ok(Some(format!(
                        "{{ {err}: {function}({value}.{err}) }}",
                        err = owned::ERR_KEY
                    ))),
                    Conversion::Identity => Err("invalid identity From conversion".into()),
                }
            }
            _ => Err(format!("unsupported Result method {name:?}")),
        }
    }

    /// The `F: From<E>` argument of `from_residual`: core's reflexive
    /// `impl<T> From<T> for T`, or a local non-generic `impl From<E> for F`.
    fn error_conversion(&self, generics: &Generics) -> Result<Conversion> {
        let unsupported = "? only converts errors through identity or local From impls";
        let Some([reference]) = generics.get("trait_refs").map(Vec::as_slice) else {
            return Err(unsupported.into());
        };
        let implementation = reference
            .pointer("/skip_binder/Untagged/kind/TraitImpl/id")
            .and_then(Value::as_u64)
            .and_then(|id| {
                self.module
                    .trait_impls
                    .iter()
                    .find(|item| item.pointer("/def_id").and_then(Value::as_u64) == Some(id))
            })
            .ok_or(unsupported)?;
        let from_trait = implementation
            .pointer("/impl_trait/id")
            .and_then(Value::as_u64)
            .and_then(|id| Id::try_from(id).ok())
            .and_then(|id| self.module.traits.get(&id))
            .is_some_and(|decl| {
                matches!(decl.item_meta.name.as_slice(), [root, module, item]
                    if root.ident() == Some("core") && module.ident() == Some("convert")
                        && item.ident() == Some("From"))
            });
        let params = implementation
            .pointer("/generics/types")
            .and_then(Value::as_array)
            .map(Vec::len);
        let local = implementation.pointer("/item_meta/is_local") == Some(&Value::Bool(true));
        if !from_trait {
            return Err(unsupported.into());
        }
        if !local {
            let path = implementation
                .pointer("/item_meta/name")
                .and_then(Value::as_array);
            let ident = |index: usize| {
                path.and_then(|path| path.get(index))
                    .and_then(|part| part.pointer("/Ident/0"))
                    .and_then(Value::as_str)
            };
            // `impl<T> From<T> for T`: both trait arguments are the one parameter.
            let parameter = serde_json::json!({ "Untagged": { "TypeVar": { "Free": 0 } } });
            let reflexive = implementation.pointer("/impl_trait/generics/types")
                == Some(&serde_json::json!([parameter, parameter]));
            return if path.is_some_and(|path| path.len() == 3)
                && ident(0) == Some("core")
                && ident(1) == Some("convert")
                && params == Some(1)
                && reflexive
            {
                Ok(Conversion::Identity)
            } else {
                Err(unsupported.into())
            };
        }
        // `impl From<E> for F`: the trait arguments are `[F, E]`.
        let types = implementation.pointer("/impl_trait/generics/types");
        let expected = generics
            .get("types")
            .and_then(|types| match types.as_slice() {
                [_, error, target] => Some(Value::Array(vec![target.clone(), error.clone()])),
                _ => None,
            });
        let [method] = implementation
            .pointer("/methods")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or_default()
        else {
            return Err(unsupported.into());
        };
        let function = method
            .pointer("/skip_binder/id")
            .and_then(Value::as_u64)
            .and_then(|id| Id::try_from(id).ok())
            .and_then(|id| self.module.functions.get(&id))
            .ok_or(unsupported)?;
        if params != Some(0)
            || expected.is_none()
            || types != expected.as_ref()
            || short_name(&function.item_meta)? != "from"
            || !function.item_meta.is_local
        {
            return Err(unsupported.into());
        }
        Ok(Conversion::Local(self.module.function_name(function)?))
    }
}

enum Conversion {
    Identity,
    /// The emitted name of a local `From::from`.
    Local(String),
}

/// Type arguments `left[i]` and `right[j]` agree for each pair.
fn same_types<const N: usize>(
    left: &Generics,
    right: &Generics,
    pairs: [(usize, usize); N],
) -> bool {
    let (Some(left), Some(right)) = (left.get("types"), right.get("types")) else {
        return false;
    };
    pairs
        .iter()
        .all(|(i, j)| left.get(*i).is_some_and(|ty| Some(ty) == right.get(*j)))
}
