//! Ordered result consumers for the checked DOM ABI. The legacy renderer
//! requires unit-returning methods and cannot consume these witnesses.
use super::*;
pub(super) mod creation;
pub(super) mod mapping;
pub(super) mod scroll;
use crate::scalar_core::optional_drops;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Consumers {
    pub(crate) done: l::Id,
    pub(crate) found: l::Id,
    pub(crate) scroll: l::Id,
}

pub(super) fn cleanup(
    cx: &Context<'_, '_>,
    frame: &Frame<'_>,
    edge: &Value,
    result: &Value,
    slots: &[l::Id],
) -> Result<()> {
    let drop = rows(edge)?.first().ok_or(SHAPE)?;
    let kind = &drop["kind"];
    require(&kind["Drop"]["place"] == result)?;
    let body: l::StructuredBody = serde_json::from_value(frame.raw.clone()).map_err(|_| SHAPE)?;
    require(optional_drops::check_result_cleanup_slot(
        &body,
        cx.records,
        frame.bound,
        kind,
    )?)?;
    unwind(frame, edge, &[result], slots)
}

// The drop plan certifies each glue and the nested termination target. Bind
// those checks to the actual slots and unwind order of this source site.
fn unwind(frame: &Frame<'_>, edge: &Value, drops: &[&Value], slots: &[l::Id]) -> Result<()> {
    let statements = rows(edge)?;
    require(statements.len() == drops.len() + slots.len() + 1)?;
    for (stmt, slot) in statements.iter().zip(drops) {
        let drop = &stmt["kind"]["Drop"];
        require(&drop["place"] == *slot)?;
        let nested = &drop["on_unwind"];
        let terminate = &rows(nested)?.last().ok_or(SHAPE)?["kind"];
        frame.end_storage(nested, slots, terminate)?;
    }
    let tail = &statements[drops.len()..];
    require(
        tail.last().ok_or(SHAPE)?["kind"] == "UnwindResume"
            && tail
                .iter()
                .zip(slots)
                .all(|(r, i)| r["kind"] == json!({"StorageDead":i})),
    )
}

pub(super) fn consume<'s>(
    cx: &Context<'_, 's>,
    frame: &Frame<'s>,
    steps: &mut Steps<'s>,
    producer: &Call<'s>,
    target: l::Id,
    ty: &Value,
) -> Result<Call<'s>> {
    let consumer = frame.call(steps.next()?, &[move_(producer.out)], 0)?;
    let callee = Frame::new(cx.decl(target)?, 1, 0)?;
    let result = &producer.out["ty"];
    mapping::payload(cx, result, ty)?;
    require(
        consumer.target == target
            && &consumer.out["ty"] == ty
            && callee.ty(0)? == ty
            && callee.ty(1)? == result
            && cx.decl(producer.target)?.signature["output"] == *result,
    )?;
    Ok(consumer)
}

impl<'s> Context<'_, 's> {
    pub(super) fn done(
        &self,
        frame: &Frame<'s>,
        steps: &mut Steps<'s>,
        call: &Call<'s>,
        slots: &[l::Id],
    ) -> Result<()> {
        if let Some(consumers) = self.consumers {
            let unit = &self.decl(consumers.done)?.signature["output"];
            require(
                unit["Untagged"]["Adt"]["builtin"] == "Tuple"
                    && unit["Untagged"]["Adt"]["generics"] == args(json!([])),
            )?;
            let end = consume(self, frame, steps, call, consumers.done, unit)?;
            cleanup(self, frame, end.unwind, call.out, slots)?;
        } else {
            let output = frame.ty(0)?;
            require(
                call.out["ty"]["Untagged"]["Adt"]["builtin"] == "Tuple"
                    && (output["Untagged"]["Adt"]["builtin"] != "Tuple"
                        || output == &call.out["ty"]),
            )?;
        }
        Ok(())
    }
    pub(super) fn effect_output(&self) -> Output {
        if self.consumers.is_some() {
            Output::CheckedResult
        } else {
            Output::Unit
        }
    }
}

// Multiple shared handles are projected separately in source argument order.
pub(super) fn link(
    cx: &Context<'_, '_>,
    call: &Call<'_>,
    host: l::Id,
    n: usize,
    record: l::Id,
) -> Result<()> {
    let d = cx.decl(call.target)?;
    let element = &d.signature["inputs"][0]["Untagged"]["Ref"][1];
    require(nominal(element)? == record)?;
    let frame = Frame::method(d, n, n, element, false)?;
    let mut steps = Steps::new(frame.root);
    let mut args = Vec::new();
    for i in 1..=n {
        frame.ref_type(frame.ty(i)?, element)?;
        let node = project(&frame.place(i)?, json!("Deref"), element);
        args.push(move_(frame.copy(
            steps.next()?,
            &field(&node, 0, &u32_ty()),
            &cx.u32_copy,
        )?));
    }
    let raw = frame.call(steps.next()?, &args, 0)?;
    require(
        raw.target == host
            && cx.records.host_regions.get(&host) == Some(&0)
            && local(raw.out)? == 0
            && raw.out["ty"] == cx.decl(host)?.signature["output"]
            && raw.out["ty"] == call.out["ty"]
            && steps.next()?["kind"] == "Return",
    )?;
    steps.done()?;
    frame.end_storage(
        raw.unwind,
        &(1..=n).rev().collect::<Vec<_>>(),
        &json!("UnwindResume"),
    )?;
    frame.check_scope(frame.root, n, &[])
}
