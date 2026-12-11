//! Check the functional matcher witness against the declared Core layout.
use super::{Element, Scalar, c};
use serde_json::Value;

pub(super) fn optional_fields(
    value: &Value,
    id: c::RecordId,
    records: &[c::RecordLayout],
    depth: usize,
) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    let Some(layout) = records.get(id.0) else {
        return false;
    };
    let Some(fields) = value.as_array() else {
        return false;
    };
    fields.len() == layout.fields.len()
        && fields
            .iter()
            .zip(&layout.fields)
            .all(|(actual, field)| matches_type(actual, field.ty, records, next))
}

fn matches_type(
    value: &Value,
    expected: c::Type,
    records: &[c::RecordLayout],
    depth: usize,
) -> bool {
    let Some(next) = depth.checked_sub(1) else {
        return false;
    };
    match expected {
        c::Type::Record(id) => value.as_object().is_some_and(|object| {
            object.len() == 2
                && object.get("record").and_then(Value::as_u64) == Some(id.0 as u64)
                && object
                    .get("fields")
                    .is_some_and(|fields| optional_fields(fields, id, records, next))
        }),
        c::Type::Vector(element) => value.as_object().is_some_and(|object| {
            object.len() == 2
                && object
                    .get("vector")
                    .and_then(|tag| serde_json::from_value::<Element>(tag.clone()).ok())
                    .is_some_and(|tag| tag.core() == element)
                && object
                    .get("item")
                    .is_some_and(|item| matches_type(item, element.ty(), records, next))
        }),
        c::Type::UInt(c::UInt::U32 | c::UInt::U8) | c::Type::Bool | c::Type::String => {
            serde_json::from_value::<Scalar>(value.clone())
                .is_ok_and(|scalar| scalar.core() == expected)
        }
        _ => false,
    }
}
