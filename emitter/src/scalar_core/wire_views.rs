//! Shared thin borrows of a checked host wire identity.
use super::{RecordContext, Result, l};
use serde_json::Value;

impl RecordContext<'_> {
    pub(crate) fn is_wire(&self, ty: &l::Type) -> bool {
        matches!(ty, l::Type::Adt(adt) if self.wire_records.contains(&adt.id))
    }
}

pub(super) fn body_region(region: &Value, bound: u64) -> bool {
    region.as_object().is_some_and(|region| region.len() == 1)
        && region["Body"].as_u64().is_some_and(|i| i < bound)
}

pub(super) fn same_record(left: &l::Type, right: &l::Type) -> bool {
    matches!((left, right), (l::Type::Adt(a), l::Type::Adt(b)) if a == b)
}

pub(super) fn check_borrow(borrow: &l::Borrow) -> Result<()> {
    if !matches!(borrow.kind, l::BorrowKind::Shared) {
        return Err("checked wire records require a shared borrow".into());
    }
    match &borrow.place.kind {
        l::PlaceKind::Local(_) => {}
        l::PlaceKind::Projection(base, l::Projection::Deref)
            if matches!(base.kind, l::PlaceKind::Local(_))
                && matches!(base.ty.get(), l::Type::Ref(_, referent, l::Mutability::Shared)
                    if same_record(referent.get(), borrow.place.ty.get())) => {}
        _ => return Err("wire borrow requires a local or same-record shared reborrow".into()),
    }
    crate::llbc_storage_plan::validate_unit_metadata(borrow)
}
