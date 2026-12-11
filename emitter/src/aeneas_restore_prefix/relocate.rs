//! Rebase checked restore dependencies on the caller's exact Core registry.
//! Block order, value IDs, effects, and control flow come from the accepted
//! LLBC lowering.
use super::{HostTargets, LayoutTables, MountTarget};
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Relocation<'a> {
    source: &'a MountTarget,
    layouts: &'a LayoutTables<'a>,
    capabilities: &'a [c::HostCapability],
    targets: &'a HostTargets,
    first: c::FunctionId,
    order: Vec<c::FunctionId>,
    records: BTreeMap<c::RecordId, c::RecordId>,
    checking: BTreeSet<c::RecordId>,
}

impl<'a> Relocation<'a> {
    pub(super) fn new(
        source: &'a MountTarget,
        layouts: &'a LayoutTables<'a>,
        capabilities: &'a [c::HostCapability],
        targets: &'a HostTargets,
        first: c::FunctionId,
    ) -> Self {
        Self {
            source,
            layouts,
            capabilities,
            targets,
            first,
            order: vec![],
            records: BTreeMap::new(),
            checking: BTreeSet::new(),
        }
    }

    pub(super) fn record(&mut self, id: c::RecordId) -> Result<c::RecordId, String> {
        if let Some(&mapped) = self.records.get(&id) {
            return Ok(mapped);
        }
        if !self.checking.insert(id) {
            return Err("recursive restore layout is outside this adapter".into());
        }
        let name = self
            .source
            .records
            .get(&id)
            .ok_or("restore record lacks an original nominal")?;
        let mapped = *self
            .layouts
            .record_ids
            .get(name)
            .ok_or("restore record is absent from the Aeneas registry")?;
        if self.records.values().any(|&other| other == mapped) {
            return Err("Aeneas restore record identities alias".into());
        }
        let before = &self
            .source
            .unit
            .records()
            .get(id.0)
            .ok_or("missing original restore layout")?
            .fields;
        let after = &self
            .layouts
            .records
            .get(mapped.0)
            .ok_or("missing Aeneas restore layout")?
            .fields;
        if before.len() != after.len() {
            return Err("Aeneas restore record has different fields".into());
        }
        for (old, new) in before.iter().zip(after) {
            if old.name != new.name || self.ty(old.ty)? != new.ty {
                return Err("Aeneas restore record has different fields".into());
            }
        }
        self.checking.remove(&id);
        self.records.insert(id, mapped);
        Ok(mapped)
    }

    fn enum_id(&self, id: c::EnumId) -> Result<c::EnumId, String> {
        let name = self
            .source
            .enums
            .get(&id)
            .ok_or("restore enum lacks an original nominal")?;
        let mapped = *self
            .layouts
            .enum_ids
            .get(name)
            .ok_or("restore enum is absent from the Aeneas registry")?;
        if self.source.unit.enums().get(id.0) != self.layouts.enums.get(mapped.0) {
            return Err("Aeneas restore enum discriminants differ".into());
        }
        Ok(mapped)
    }

    fn vector(&mut self, element: c::VectorElement) -> Result<c::VectorElement, String> {
        match element {
            c::VectorElement::Record(id) => Ok(c::VectorElement::Record(self.record(id)?)),
            primitive => Ok(primitive),
        }
    }

    fn ty(&mut self, ty: c::Type) -> Result<c::Type, String> {
        Ok(match ty {
            c::Type::Record(id) => c::Type::Record(self.record(id)?),
            c::Type::WireRecord(id) => c::Type::WireRecord(self.record(id)?),
            c::Type::OptionalWireRecord(id) => c::Type::OptionalWireRecord(self.record(id)?),
            c::Type::WireVector(id) => c::Type::WireVector(self.record(id)?),
            c::Type::Enum(id) => c::Type::Enum(self.enum_id(id)?),
            c::Type::Vector(element) => c::Type::Vector(self.vector(element)?),
            c::Type::RecordRef { record, access } => c::Type::RecordRef {
                record: self.record(record)?,
                access,
            },
            scalar @ (c::Type::UInt(_)
            | c::Type::Bool
            | c::Type::Unit
            | c::Type::Str
            | c::Type::String) => scalar,
            _ => return Err("restore body uses an unsupported Core type".into()),
        })
    }

    fn types(&mut self, types: &[c::Type]) -> Result<Vec<c::Type>, String> {
        types.iter().map(|&ty| self.ty(ty)).collect()
    }

    pub(super) fn host(
        &mut self,
        from: c::HostCapabilityId,
    ) -> Result<c::HostCapabilityId, String> {
        let source = self
            .source
            .unit
            .host_capabilities()
            .get(from.0)
            .ok_or("missing original restore host")?;
        let parameters = self.types(&source.parameters)?;
        let result = self.ty(source.result)?;
        let mut candidates = Vec::new();
        if let Some(import) = self
            .source
            .bindings
            .wire_imports
            .iter()
            .find(|host| host.capability == from)
        {
            candidates.extend(
                self.targets
                    .wire_imports
                    .iter()
                    .filter(|host| {
                        host.specifier == import.specifier
                            && host.exported_name == import.exported_name
                    })
                    .map(|host| host.capability),
            );
        } else if let Some(field) = self
            .source
            .bindings
            .wire_fields
            .iter()
            .find(|field| field.capability == from)
        {
            candidates.extend(
                self.targets
                    .wire_fields
                    .iter()
                    .filter(|target| {
                        field.field == target.field
                            && self
                                .capabilities
                                .get(target.capability.0)
                                .is_some_and(|host| host.parameters == parameters)
                    })
                    .map(|target| target.capability),
            );
        } else {
            return Err("restore body requires its original wire host capability".into());
        }
        let [id] = candidates.as_slice() else {
            return Err("Aeneas restore host is missing or ambiguous".into());
        };
        let target = self
            .capabilities
            .get(id.0)
            .ok_or("missing Aeneas restore host capability")?;
        let expected_name = if let Some(field) = self
            .source
            .bindings
            .wire_fields
            .iter()
            .find(|field| field.capability == from)
        {
            let [c::Type::WireRecord(record)] = parameters.as_slice() else {
                return Err("restore field host must read its wire receiver".into());
            };
            format!("@wire/{}/{}", record.0, field.field)
        } else {
            source.name.clone()
        };
        if target.name != expected_name
            || target.parameters != parameters
            || target.result != result
            || self
                .targets
                .imports
                .iter()
                .chain(&self.targets.owned_imports)
                .any(|host| host.capability == *id)
            || self
                .targets
                .external
                .as_ref()
                .is_some_and(|abi| abi.effect(*id).is_some())
        {
            return Err("Aeneas restore host signature or authority differs".into());
        }
        Ok(*id)
    }

    pub(super) fn function(&mut self, from: c::FunctionId) -> Result<c::FunctionId, String> {
        if let Some(index) = self.order.iter().position(|&original| original == from) {
            return Ok(c::FunctionId(self.first.0 + index + 1));
        }
        if from.0 == 0
            || self.source.unit.functions().get(from.0).is_none()
            || self.order.len() == 32
        {
            return Err("invalid original restore dependency".into());
        }
        let offset = self
            .first
            .0
            .checked_add(self.order.len() + 1)
            .ok_or("restore function ID overflow")?;
        let mapped = c::FunctionId(offset);
        self.order.push(from);
        Ok(mapped)
    }

    pub(super) fn lower(mut self) -> Result<Vec<c::Function>, String> {
        let mut bodies = Vec::new();
        while let Some(&id) = self.order.get(bodies.len()) {
            let mut function = self.source.unit.functions()[id.0].ir().clone();
            function.parameters = self.types(&function.parameters)?;
            function.result = self.ty(function.result)?;
            for block in &mut function.blocks {
                for (_, ty) in &mut block.parameters {
                    *ty = self.ty(*ty)?;
                }
                for instruction in &mut block.instructions {
                    self.operation(&mut instruction.operation)?;
                }
            }
            bodies.push(function);
        }
        Ok(bodies)
    }

    fn operation(&mut self, operation: &mut c::Operation) -> Result<(), String> {
        match operation {
            c::Operation::EnumConstruct { layout, .. } => *layout = self.enum_id(*layout)?,
            c::Operation::VectorEmpty(element) => *element = self.vector(*element)?,
            c::Operation::Record { record, .. } => *record = self.record(*record)?,
            c::Operation::Call { function, .. } => *function = self.function(*function)?,
            c::Operation::HostCall { capability, .. } => *capability = self.host(*capability)?,
            c::Operation::Compare { ty, .. } => *ty = self.ty(*ty)?,
            c::Operation::Copy(_)
            | c::Operation::Cast { .. }
            | c::Operation::Binary { .. }
            | c::Operation::WireVectorLength(_)
            | c::Operation::WireVectorIndex { .. }
            | c::Operation::RecordField { .. }
            | c::Operation::RecordUpdate { .. }
            | c::Operation::VectorAppendWithCapacityTrap { .. }
            | c::Operation::StringAsStr(_)
            | c::Operation::StringFromStr(_)
            | c::Operation::StrTrim(_)
            | c::Operation::StrIsEmpty(_)
            | c::Operation::Literal(c::Value::Unit | c::Value::Bool(_) | c::Value::UInt { .. }) => {
            }
            _ => return Err("original restore uses an unsupported Core operation".into()),
        }
        Ok(())
    }
}
