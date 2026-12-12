//! Nominal immutable record layouts and structural value admission.
use crate::{EnumLayout, PointerWidth, Type, Value, VectorElement};
use std::{collections::BTreeSet, sync::Arc};
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RecordId(pub usize);
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordField {
    pub name: String,
    pub ty: Type,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordLayout {
    pub fields: Vec<RecordField>,
}
/// Immutable aggregate storage. Sharing has no observable identity in Core.
/// ```compile_fail
/// use core_ir::RecordValue;
/// fn mutate(value: &RecordValue) { value.fields()[0] = core_ir::Value::Unit; }
/// ```
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordValue(Arc<RecordData>);
#[derive(Debug, PartialEq, Eq)]
struct RecordData {
    record: RecordId,
    fields: Vec<Value>,
}
impl RecordValue {
    pub(crate) fn new(record: RecordId, fields: Vec<Value>) -> Self {
        Self(Arc::new(RecordData { record, fields }))
    }
    pub fn record_id(&self) -> RecordId {
        self.0.record
    }
    pub fn fields(&self) -> &[Value] {
        &self.0.fields
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordError {
    ArrayField { record: RecordId, field: usize },
    ByteSliceField { record: RecordId, field: usize },
    StringField { record: RecordId, field: usize },
    ReferenceField { record: RecordId, field: usize },
    UnknownRecord(RecordId),
    DuplicateField { record: RecordId, name: String },
    ResultField { record: RecordId, field: usize },
    RecursiveLayouts,
}
impl std::fmt::Display for RecordError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for RecordError {}
// Kahn traversal accepts any declaration order and detects by-value cycles.
// No recursive host traversal or source-type-ID ordering assumption is needed.
pub(crate) fn validate_layouts(layouts: &[RecordLayout]) -> Result<(), RecordError> {
    let mut pending = vec![0usize; layouts.len()];
    let mut parents = vec![Vec::new(); layouts.len()];
    for (i, layout) in layouts.iter().enumerate() {
        let mut names = BTreeSet::new();
        for (index, field) in layout.fields.iter().enumerate() {
            if matches!(field.ty, Type::Array { .. }) {
                return Err(RecordError::ArrayField {
                    record: RecordId(i),
                    field: index,
                });
            }
            if matches!(field.ty, Type::Result(_)) {
                return Err(RecordError::ResultField {
                    record: RecordId(i),
                    field: index,
                });
            }
            if field.ty == Type::ByteSlice {
                return Err(RecordError::ByteSliceField {
                    record: RecordId(i),
                    field: index,
                });
            }
            if matches!(
                field.ty,
                Type::Str | Type::Option(crate::OptionPayload::Str)
            ) {
                return Err(RecordError::StringField {
                    record: RecordId(i),
                    field: index,
                });
            }
            if matches!(
                field.ty,
                Type::RecordRef { .. }
                    | Type::External(_)
                    | Type::WireRecord(_)
                    | Type::OptionalWireRecord(_)
                    | Type::WireVector(_)
            ) {
                return Err(RecordError::ReferenceField {
                    record: RecordId(i),
                    field: index,
                });
            }
            if !names.insert(&field.name) {
                return Err(RecordError::DuplicateField {
                    record: RecordId(i),
                    name: field.name.clone(),
                });
            }
            if let Type::Record(id)
            | Type::OptionalRecord(id)
            | Type::Option(crate::OptionPayload::Record(id))
            | Type::Vector(VectorElement::Record(id)) = field.ty
            {
                if id.0 >= layouts.len() {
                    return Err(RecordError::UnknownRecord(id));
                }
                pending[i] += 1;
                parents[id.0].push(i);
            }
        }
    }
    let mut ready: Vec<_> = pending
        .iter()
        .enumerate()
        .filter_map(|(i, n)| (*n == 0).then_some(i))
        .collect();
    let mut count = 0;
    while let Some(i) = ready.pop() {
        count += 1;
        for &parent in &parents[i] {
            pending[parent] -= 1;
            if pending[parent] == 0 {
                ready.push(parent);
            }
        }
    }
    if count != layouts.len() {
        return Err(RecordError::RecursiveLayouts);
    }
    Ok(())
}
pub(crate) enum ValueError {
    Shape,
    Range,
}
pub(crate) fn check_value(
    value: &Value,
    expected: Type,
    layouts: &[RecordLayout],
    enums: &[EnumLayout],
    profile: PointerWidth,
) -> Result<(), ValueError> {
    let mut work = vec![(value, expected)];
    while let Some((value, ty)) = work.pop() {
        if value.ty() != ty {
            return Err(ValueError::Shape);
        }
        match value {
            Value::Array(array) => {
                let Type::Array { element, length } = ty else {
                    return Err(ValueError::Shape);
                };
                if array.element_type() != element || array.length() != length {
                    return Err(ValueError::Shape);
                }
                if u128::from(length) >= crate::UInt::Usize.modulus(profile) {
                    return Err(ValueError::Range);
                }
                work.extend(
                    array
                        .elements()
                        .iter()
                        .map(|value| (value, Type::UInt(element))),
                );
            }
            Value::Record(value)
            | Value::OptionalRecord {
                payload: Some(value),
                ..
            } => {
                if let Type::OptionalRecord(expected) = ty
                    && expected != value.record_id()
                {
                    return Err(ValueError::Shape);
                }
                let layout = layouts.get(value.record_id().0).ok_or(ValueError::Shape)?;
                if layout.fields.len() != value.fields().len() {
                    return Err(ValueError::Shape);
                }
                work.extend(
                    value
                        .fields()
                        .iter()
                        .zip(&layout.fields)
                        .map(|(v, f)| (v, f.ty)),
                );
            }
            Value::UInt { ty, value } => {
                if u128::from(*value) >= ty.modulus(profile) {
                    return Err(ValueError::Range);
                }
            }
            Value::ByteSlice(bytes) => {
                if bytes.len() as u128 > u128::from(u32::MAX) {
                    return Err(ValueError::Range);
                }
            }
            Value::Vector { element, elements } => {
                if elements.len() as u128 >= crate::UInt::Usize.modulus(profile) {
                    return Err(ValueError::Range);
                }
                work.extend(elements.iter().map(|value| (value, element.ty())));
            }
            Value::Enum {
                layout,
                discriminant,
            } => {
                let declared = enums.get(layout.0).ok_or(ValueError::Shape)?;
                if !declared.discriminants.contains(discriminant) {
                    return Err(ValueError::Range);
                }
            }
            Value::Option {
                payload,
                value: Some(value),
            } => work.push((value, payload.ty())),
            Value::Result {
                layout,
                arm,
                payload,
            } => work.push((payload, layout.payload(*arm))),
            Value::RecordRef(_) => return Err(ValueError::Shape),
            Value::External(_)
            | Value::WireRecord { .. }
            | Value::WireVector { .. }
            | Value::OptionalWireRecord { .. }
            | Value::OptionalRecord { payload: None, .. }
            | Value::Option { value: None, .. }
            | Value::Str(_)
            | Value::String(_)
            | Value::I32(_)
            | Value::F64(_)
            | Value::Bool(_)
            | Value::Unit => {}
        }
    }
    Ok(())
}
