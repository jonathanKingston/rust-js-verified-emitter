//! Ordered result consumers for the checked DOM ABI. The legacy renderer
//! requires unit-returning methods and cannot consume these witnesses.
use super::*;
pub(super) mod mapping;
use crate::scalar_core::optional_drops;

#[derive(Clone, Copy)]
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
    let (drop, tail) = rows(edge)?.split_first().ok_or(SHAPE)?;
    let kind = &drop["kind"];
    require(&kind["Drop"]["place"] == result)?;
    let body: l::StructuredBody = serde_json::from_value(frame.raw.clone()).map_err(|_| SHAPE)?;
    require(optional_drops::check_result_cleanup_slot(
        &body,
        cx.records,
        frame.bound,
        kind,
    )?)?;
    let nested = &kind["Drop"]["on_unwind"];
    let terminate = &rows(nested)?.last().ok_or(SHAPE)?["kind"];
    frame.end_storage(nested, slots, terminate)?;
    require(
        tail.len() == slots.len() + 1
            && tail.last().ok_or(SHAPE)?["kind"] == "UnwindResume"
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
    let adt: l::Untagged<l::Type> = serde_json::from_value(result.clone()).map_err(|_| SHAPE)?;
    let l::Type::Adt(adt) = adt.get() else {
        return Err(SHAPE.into());
    };
    require(
        cx.records.result_payloads(adt)?.is_some()
            && result["Untagged"]["Adt"]["generics"]["types"][0] == *ty
            && consumer.target == target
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
        let unit = frame.ty(0)?;
        if let Some(consumers) = self.consumers {
            let end = consume(self, frame, steps, call, consumers.done, unit)?;
            cleanup(self, frame, end.unwind, call.out, slots)?;
        } else {
            require(&call.out["ty"] == unit)?;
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
