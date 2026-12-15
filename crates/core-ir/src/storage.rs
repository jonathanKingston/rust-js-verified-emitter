//! Typed mutable record identity foundation. Not yet an IR opcode or source ABI.
use crate::{PointerWidth, RecordId, RecordLayout, RecordValue, Type, Value};
use std::{collections::BTreeMap, fmt, sync::Arc};

/// Capability to use a handle; this does not assert Rust noalias/uniqueness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecordAccess {
    ReadOnly,
    ReadWrite,
}

/// Opaque identity in a single storage context.
/// ```compile_fail
/// use core_ir::RecordHandle;
/// let forged = RecordHandle { slot: 0 };
/// ```
#[derive(Debug, Clone)]
pub struct RecordHandle {
    owner: Arc<()>,
    slot: usize,
    record: RecordId,
    access: RecordAccess,
}
impl RecordHandle {
    pub fn record_id(&self) -> RecordId {
        self.record
    }
    pub fn access(&self) -> RecordAccess {
        self.access
    }
    pub fn shared(&self) -> Self {
        Self {
            access: RecordAccess::ReadOnly,
            ..self.clone()
        }
    }
    pub fn aliases(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.owner, &other.owner) && self.slot == other.slot
    }
}
impl PartialEq for RecordHandle {
    fn eq(&self, other: &Self) -> bool {
        self.aliases(other) && self.record == other.record && self.access == other.access
    }
}
impl Eq for RecordHandle {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StorageError {
    ForeignHandle,
    ReadOnly,
    UnknownRecord(RecordId),
    UnknownField { record: RecordId, field: usize },
    ExpectedScalarField,
    ExpectedRecordField,
    ValueShape,
    ValueRange,
}
impl fmt::Display for StorageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for StorageError {}

#[derive(Debug)]
enum Field {
    Scalar(Value),
    Record(usize),
}
#[derive(Debug)]
struct Node {
    record: RecordId,
    fields: Vec<Field>,
}

/// A typed context-bound heap. It is deliberately not Clone: copying its brand
/// without sharing its state would change handle/alias meaning.
#[derive(Debug)]
pub struct RecordStorage {
    owner: Arc<()>,
    layouts: Arc<[RecordLayout]>,
    enums: Arc<[crate::EnumLayout]>,
    profile: PointerWidth,
    nodes: Vec<Node>,
}
impl RecordStorage {
    pub(crate) fn new(
        layouts: Arc<[RecordLayout]>,
        enums: Arc<[crate::EnumLayout]>,
        profile: PointerWidth,
    ) -> Self {
        Self {
            owner: Arc::new(()),
            layouts,
            enums,
            profile,
            nodes: vec![],
        }
    }
    pub fn profile(&self) -> PointerWidth {
        self.profile
    }
    fn handle(&self, slot: usize, access: RecordAccess) -> RecordHandle {
        RecordHandle {
            owner: Arc::clone(&self.owner),
            slot,
            record: self.nodes[slot].record,
            access,
        }
    }
    pub(crate) fn is_for(
        &self,
        layouts: &Arc<[RecordLayout]>,
        enums: &Arc<[crate::EnumLayout]>,
        profile: PointerWidth,
    ) -> bool {
        Arc::ptr_eq(&self.layouts, layouts)
            && Arc::ptr_eq(&self.enums, enums)
            && self.profile == profile
    }
    pub(crate) fn validate_handle(&self, handle: &RecordHandle) -> Result<(), StorageError> {
        self.node(handle).map(|_| ())
    }
    fn node(&self, handle: &RecordHandle) -> Result<&Node, StorageError> {
        if !Arc::ptr_eq(&self.owner, &handle.owner) {
            return Err(StorageError::ForeignHandle);
        }
        let node = self
            .nodes
            .get(handle.slot)
            .ok_or(StorageError::ForeignHandle)?;
        if node.record != handle.record {
            return Err(StorageError::ForeignHandle);
        }
        Ok(node)
    }
    fn field_type(&self, handle: &RecordHandle, field: usize) -> Result<Type, StorageError> {
        let node = self.node(handle)?;
        self.layouts[node.record.0]
            .fields
            .get(field)
            .map(|f| f.ty)
            .ok_or(StorageError::UnknownField {
                record: node.record,
                field,
            })
    }
    fn writable(&self, handle: &RecordHandle) -> Result<(), StorageError> {
        self.node(handle)?;
        if handle.access != RecordAccess::ReadWrite {
            return Err(StorageError::ReadOnly);
        }
        Ok(())
    }
    fn check(&self, value: &Value, ty: Type) -> Result<(), StorageError> {
        crate::records::check_value(value, ty, &self.layouts, &self.enums, self.profile).map_err(
            |e| match e {
                crate::records::ValueError::Shape => StorageError::ValueShape,
                crate::records::ValueError::Range => StorageError::ValueRange,
            },
        )
    }
    // Validate before calling. Each by-value occurrence gets fresh nodes, even
    // when the immutable input happens to share Arc storage.
    fn insert_value(&mut self, value: RecordValue) -> usize {
        let root = self.nodes.len();
        self.nodes.push(Node {
            record: value.record_id(),
            fields: vec![],
        });
        let mut pending = vec![(root, value)];
        while let Some((slot, value)) = pending.pop() {
            let mut fields = vec![];
            for field in value.fields() {
                fields.push(match field {
                    Value::Record(child) => {
                        let child_slot = self.nodes.len();
                        self.nodes.push(Node {
                            record: child.record_id(),
                            fields: vec![],
                        });
                        pending.push((child_slot, child.clone()));
                        Field::Record(child_slot)
                    }
                    Value::Array(_)
                    | Value::ByteSlice(_)
                    | Value::Str(_)
                    | Value::Result { .. }
                    | Value::RecordRef(_)
                    | Value::External(_)
                    | Value::WireRecord { .. }
                    | Value::WireVector { .. }
                    | Value::OptionalWireRecord { .. } => {
                        unreachable!("validated immutable record payload")
                    }
                    scalar @ (Value::Unit
                    | Value::Bool(_)
                    | Value::I32(_)
                    | Value::F64(_)
                    | Value::UInt { .. }
                    | Value::String(_)
                    | Value::Vector { .. }
                    | Value::Enum { .. }
                    | Value::OptionalRecord { .. }
                    | Value::Option { .. }) => Field::Scalar(scalar.clone()),
                });
            }
            self.nodes[slot].fields = fields;
        }
        root
    }
    pub fn allocate(
        &mut self,
        record: RecordId,
        fields: Vec<Value>,
        access: RecordAccess,
    ) -> Result<RecordHandle, StorageError> {
        if self.layouts.get(record.0).is_none() {
            return Err(StorageError::UnknownRecord(record));
        }
        let value = Value::record(record, fields);
        self.check(&value, Type::Record(record))?;
        let Value::Record(value) = value else {
            unreachable!("record constructor")
        };
        let slot = self.insert_value(value);
        Ok(self.handle(slot, access))
    }
    /// Projecting keeps the current child node identity and cannot strengthen access.
    pub fn project(
        &self,
        handle: &RecordHandle,
        field: usize,
    ) -> Result<RecordHandle, StorageError> {
        self.field_type(handle, field)?;
        let Field::Record(slot) = self.node(handle)?.fields[field] else {
            return Err(StorageError::ExpectedRecordField);
        };
        Ok(self.handle(slot, handle.access))
    }
    pub fn read_scalar(&self, handle: &RecordHandle, field: usize) -> Result<Value, StorageError> {
        self.field_type(handle, field)?;
        match &self.node(handle)?.fields[field] {
            Field::Scalar(value) => Ok(value.clone()),
            Field::Record(_) => Err(StorageError::ExpectedScalarField),
        }
    }
    /// An explicit immutable deep snapshot, never an implicit source Move.
    pub fn snapshot(&self, handle: &RecordHandle) -> Result<Value, StorageError> {
        self.node(handle)?;
        let mut ready = BTreeMap::<usize, Value>::new();
        let mut pending = vec![(handle.slot, false)];
        while let Some((slot, expanded)) = pending.pop() {
            if ready.contains_key(&slot) {
                continue;
            }
            let node = &self.nodes[slot];
            if expanded {
                let fields = node
                    .fields
                    .iter()
                    .map(|field| match field {
                        Field::Scalar(value) => value.clone(),
                        Field::Record(child) => ready[child].clone(),
                    })
                    .collect();
                ready.insert(slot, Value::record(node.record, fields));
            } else {
                pending.push((slot, true));
                for field in &node.fields {
                    if let Field::Record(child) = field {
                        pending.push((*child, false));
                    }
                }
            }
        }
        Ok(ready
            .remove(&handle.slot)
            .expect("validated acyclic layout graph"))
    }
    /// Store a by-value payload. Validation precedes allocation and mutation.
    pub fn write_value(
        &mut self,
        handle: &RecordHandle,
        field: usize,
        value: Value,
    ) -> Result<(), StorageError> {
        self.writable(handle)?;
        let ty = self.field_type(handle, field)?;
        self.check(&value, ty)?;
        let field_value = match value {
            Value::Array(_)
            | Value::ByteSlice(_)
            | Value::Str(_)
            | Value::Result { .. }
            | Value::RecordRef(_)
            | Value::External(_)
            | Value::WireRecord { .. }
            | Value::WireVector { .. }
            | Value::OptionalWireRecord { .. } => {
                unreachable!("validated immutable record payload")
            }
            Value::Record(value) => Field::Record(self.insert_value(value)),
            scalar @ (Value::Unit
            | Value::Bool(_)
            | Value::I32(_)
            | Value::F64(_)
            | Value::UInt { .. }
            | Value::String(_)
            | Value::Vector { .. }
            | Value::Enum { .. }
            | Value::OptionalRecord { .. }
            | Value::Option { .. }) => Field::Scalar(scalar),
        };
        self.nodes[handle.slot].fields[field] = field_value;
        Ok(())
    }
    /// Link/move an existing writable node, preserving its identity. This is
    /// distinct from copying a by-value payload; it asserts no source noalias fact.
    pub fn replace_record_field(
        &mut self,
        parent: &RecordHandle,
        field: usize,
        child: &RecordHandle,
    ) -> Result<(), StorageError> {
        self.writable(parent)?;
        self.writable(child)?;
        let Type::Record(expected) = self.field_type(parent, field)? else {
            return Err(StorageError::ExpectedRecordField);
        };
        if child.record != expected {
            return Err(StorageError::ValueShape);
        }
        self.nodes[parent.slot].fields[field] = Field::Record(child.slot);
        Ok(())
    }
}
