use crate::llbc;
/// Only a hint for selecting the validator. No capability originates here.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum RecordInput {
    Product,
    External,
}

pub(super) fn is_local_record(source: &llbc::Source, ty: &llbc::Type) -> bool {
    let t = &source.translated;

    let llbc::Type::Adt(a) = ty else { return false };
    a.builtin.is_none()
        && t.type_decls
            .get(a.id)
            .and_then(Option::as_ref)
            .is_some_and(|d| {
                d.def_id == a.id && d.item_meta.is_local && d.kind["Struct"].is_array()
            })
}

pub fn record_root(source: &llbc::Source, d: &llbc::Declaration) -> Option<RecordInput> {
    let local_record = |ty| is_local_record(source, ty);
    let sig = serde_json::from_value::<llbc::Signature>(d.signature.clone()).ok()?;
    let first = sig.inputs.first()?;
    // Borrowed scalar projections need only the product checker.
    // Mutable receivers, collection views and generated release
    // operations must instead pass the external ABI's witnesses.
    if let llbc::Type::Ref(_, inner, mode) = first.get()
        && local_record(inner.get())
    {
        if matches!(mode, llbc::Mutability::Shared)
            && sig.inputs[1..].iter().all(|arg| match arg.get() {
                llbc::Type::Scalar(llbc::Scalar::Bool) => true,
                llbc::Type::Scalar(llbc::Scalar::Integer(llbc::IntegerType::Unsigned(width))) => {
                    width == "U32"
                }
                _ => false,
            })
            && matches!(sig.output.get(), llbc::Type::Scalar(_))
        {
            // A borrowed vector field has its own checked Index witness.
            if crate::scalar_core::vectors::Intrinsics::type_metadata(source)
                .ok()
                .and_then(|v| v.vector_field(source, d))
                .is_some()
            {
                return None;
            }
            return Some(RecordInput::Product);
        }
        return Some(RecordInput::External);
    }
    if local_record(first.get())
        && d.body["Structured"]["locals"]["locals"][1]["mutable"] == true
        && matches!(sig.inputs.as_slice(), [_] | [_, _])
    {
        return Some(RecordInput::External);
    }
    if sig.inputs.len() == 1
        && local_record(first.get())
        && d.body["Structured"]["body"]["statements"]
            .as_array()
            .is_some_and(|steps| {
                steps
                    .iter()
                    .any(|s| s["kind"]["Drop"]["place"]["kind"]["Local"] == 1)
            })
    {
        return Some(RecordInput::External);
    }
    sig.inputs
        .iter()
        .any(|arg| local_record(arg.get()))
        .then_some(RecordInput::Product)
}
