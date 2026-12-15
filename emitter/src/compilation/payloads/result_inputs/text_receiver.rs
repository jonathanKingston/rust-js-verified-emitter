//! An unused standard String inside Result is released by the generic
//! Result destructor. This is not evidence for a direct String destructor,
//! a moved payload or an arbitrary product containing an allocation.
use super::*;
use crate::compilation::string_arguments::checked_string;
use c::{OptionPayload, ResultPayload, ResultType};
use l::{Operand, PlaceKind, Rvalue, StatementKind as S};
use scalar_core::{optional_drops, owned_text::Intrinsics};

const BAD: &str = "expected the closed text Result receiver and conditional release";

pub(in crate::compilation::payloads) struct Checked {
    pub(in crate::compilation::payloads) source: l::Adt,
    pub(in crate::compilation::payloads) layout: ResultType,
}

pub(in crate::compilation::payloads) fn identify(
    ctx: &Context<'_>,
    d: &l::Declaration,
) -> Result<Option<Checked>> {
    let Some(standard) = ctx.result else {
        return Ok(None);
    };
    let input = &d.signature["inputs"][0];
    let Some(raw) = input["Untagged"].get("Adt") else {
        return Ok(None);
    };
    let a: l::Adt = serde_json::from_value(raw.clone()).map_err(|_| BAD)?;
    if a.id != standard.def_id {
        return Ok(None);
    }
    let [ok, err] = l::result_schema::payloads(standard, &a)?.ok_or(BAD)?;
    let string = |t: &l::Type| {
        matches!(t,l::Type::Adt(p) if ctx.source.translated.type_decls
        .get(p.id).and_then(Option::as_ref).is_some_and(|t| t.item_meta.lang_item.as_deref()==Some("String")))
    };
    let (index, other) = match (string(ok.get()), string(err.get())) {
        (false, false) => return Ok(None),
        (true, false) => (0, err.get()),
        (false, true) => (1, ok.get()),
        _ => return Err(BAD.into()),
    };
    let types = &a.generics["types"];
    checked_string(
        ctx.source,
        &Intrinsics::identify(ctx.source)?,
        &types[index],
    )?;
    let word = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    let b = &d.body["Structured"];
    let slots = b["locals"]["locals"].as_array().ok_or(BAD)?;
    if !other.unsigned("U32")
        || types[1 - index] != word
        || *input != conversion::adt(a.id, json!(types))
        || d.signature["inputs"] != json!([input])
        || d.signature["output"] != word
        || b["bound_body_regions"] != 1
        || slots.len() < 2
        || slots[1]["ty"] != *input
        || slots
            .iter()
            .enumerate()
            .any(|(i, s)| s["mutable"] != (i == 0) || i != 1 && s["ty"] != word)
    {
        return Err(BAD.into());
    }
    // Charon emits a single instantiated call to Destruct<Result<T,E>>.
    // Validate the original pointer, receiver, binder, and both exit edges.
    let glue = optional_drops::Intrinsics::identify(ctx.source, None)?.result_destructor()?;
    let drop = &b["body"]["statements"][2]["kind"];
    let unwind = &drop["Drop"]["on_unwind"];
    let Some([dead, resume]) = unwind["statements"].as_array().map(Vec::as_slice) else {
        return Err(BAD.into());
    };
    if dead["kind"] != json!({"StorageDead":1})
        || resume["kind"] != "UnwindResume"
        || *drop
            != json!({"Drop":{
                "place":{"kind":{"Local":1},"ty":input},"kind":"Conditional","on_unwind":unwind,
                "fn_ptr":{"kind":{"Fun":glue},"generics":{"regions":[{"Body":0}],"types":types,"const_generics":[],"trait_refs":[]}}
            }})
    {
        return Err(BAD.into());
    }
    let mut arms = [ResultPayload::Value(OptionPayload::UInt(c::UInt::U32)); 2];
    arms[index] = ResultPayload::Value(OptionPayload::String);
    Ok(Some(Checked {
        source: a,
        layout: ResultType::new(arms[0], arms[1]),
    }))
}

impl Checked {
    /// Preserve the switch and both lifetime ends. Only the exact
    /// allocation-only release above has no observable runtime action.
    pub(in crate::compilation::payloads) fn steps<'a>(
        &self,
        body: &'a l::StructuredBody,
    ) -> Result<Vec<&'a l::Statement>> {
        let [live, dispatch, release, dead, ret] = body.body.statements.as_slice() else {
            return Err(BAD.into());
        };
        let S::Switch(sw) = &dispatch.kind else {
            return Err(BAD.into());
        };
        if !matches!(live.kind, S::StorageLive(0))
            || !matches!(&sw.data.scrutinee,l::Scrutinee::Discriminant(p) if matches!(p.kind,PlaceKind::Local(1))
                && matches!(p.ty.get(),l::Type::Adt(a) if *a==self.source))
            || sw.branches.len() != 2
            || sw.branches.iter().any(|branch| {
                branch.statements.iter().any(|s| match &s.kind {
                    S::StorageLive(i) | S::StorageDead(i) => *i < 2,
                    S::Assign(
                        p,
                        Rvalue::Use(arg @ (Operand::Const(_) | Operand::Copy(..)), flag),
                    ) => {
                        !matches!(p.kind,PlaceKind::Local(i) if i!=1)
                            || !arg.ty().unsigned("U32")
                            || *flag != "Yes"
                    }
                    _ => true,
                })
            })
            || !matches!(release.kind, S::Drop { .. })
            || !matches!(dead.kind, S::StorageDead(1))
            || !matches!(ret.kind, S::Return)
        {
            return Err(BAD.into());
        }
        Ok(vec![live, dispatch, dead, ret])
    }
}
