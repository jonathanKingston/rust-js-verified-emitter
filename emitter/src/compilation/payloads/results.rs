//! Keep source constructors and matches in Core's checked Result type.
//! Export/nesting is an explicit typed elimination into two Option slots,
//! never relaxation of ResultExport or ResultField.
use super::*;
pub(super) use c::result_packing::pack;
use c::{FunctionId, ResultType};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Work {
    Source(usize),
    Pack(ResultType, c::RecordId),
}

fn slot(ty: Type) -> Result<c::OptionPayload> {
    c::OptionPayload::of(ty).ok_or_else(|| "invalid Result payload".into())
}
impl Context<'_> {
    pub(super) fn packed(&mut self, layout: ResultType) -> Result<(FunctionId, c::RecordId)> {
        if let Some((i, Work::Pack(_, id))) = self
            .queue
            .iter()
            .enumerate()
            .find(|(_, w)| matches!(w,Work::Pack(t,_) if *t==layout))
        {
            return Ok((FunctionId(i), *id));
        }
        let fields = c::result_packing::fields(layout)?;
        let record = self.record(fields)?;
        self.sums.insert(record, Sum::Result);
        let function = FunctionId(self.queue.len());
        self.queue.push(Work::Pack(layout, record));
        Ok((function, record))
    }

    pub(super) fn result_type(&mut self, a: &l::Adt, depth: usize) -> Result<ResultType> {
        if depth == 0
            && let Some(receiver) = &self.text_receiver
            && receiver.source == *a
        {
            return Ok(receiver.layout);
        }
        let decl = self.result.ok_or("missing standard Result")?;
        let [ok, err] = l::result_schema::payloads(decl, a)?.ok_or("invalid standard Result")?;
        let mut side = |index: usize, t: &l::Type| -> Result<c::ResultPayload> {
            let mut ty = self.value(t, depth + 1)?;
            if ty == Type::Unit
                && !scalar_core::vectors::external_remove::canonical_unit(
                    self.source,
                    &a.generics["types"][index],
                )
            {
                return Err("expected canonical unit Result payload".into());
            }
            if let Type::Result(layout) = ty {
                ty = Type::Record(self.packed(layout)?.1);
            }
            Ok(c::ResultPayload::Value(slot(ty)?))
        };
        Ok(ResultType::new(side(0, ok.get())?, side(1, err.get())?))
    }
}

pub(super) fn export(
    functions: &mut Vec<c::Function>,
    context: &mut Context,
    root: usize,
) -> Result<FunctionId> {
    let f = &functions[root];
    let Type::Result(layout) = f.result else {
        return Ok(FunctionId(root));
    };
    let parameters = f.parameters.clone();
    let (packer, record) = context.packed(layout)?;
    if packer.0 >= functions.len() {
        return Err("missing public Result packer".into());
    }
    let export = FunctionId(functions.len());
    functions.push(c::result_packing::wrapper(
        parameters,
        FunctionId(root),
        packer,
        record,
    ));
    Ok(export)
}
