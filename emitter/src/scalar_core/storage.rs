//! Storage adaptations within the existing LLBC lowerer. Plans are mandatory.
use super::*;
/// Discovery permits region arguments; strict source planning validates them
/// before any reference-bearing body is lowered. Pure calls retain direct_call.
pub(crate) fn discover_call(call: &l::CallStatement) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    if reference
        .generics
        .iter()
        .any(|(k, v)| k != "regions" && !v.is_empty())
    {
        return Err("storage call refuses non-region generics".into());
    }
    let Some((last, prefix)) = call.on_unwind.statements.split_last() else {
        return Err("call requires unwind resume".into());
    };
    if !matches!(last.kind, l::StatementKind::UnwindResume)
        || prefix
            .iter()
            .any(|s| !matches!(s.kind, l::StatementKind::StorageDead(_)))
    {
        return Err("call refuses unwind effects".into());
    }
    let l::FunctionKind::Fun(id) = reference.kind;
    Ok(id)
}
struct Address {
    local: l::Id,
    field: Option<usize>,
    ty: c::Type,
}
impl Lower<'_> {
    fn storage_address(&self, p: &l::Place) -> Result<Option<Address>> {
        let Some(plan) = self.storage_plan else {
            return Ok(None);
        };
        let ty = self.records.ty(p.ty.get())?;
        match &p.kind {
            l::PlaceKind::Local(id) => {
                if self.locals.get(id) != Some(&ty) {
                    return Err("storage local annotation mismatch".into());
                }
                Ok(
                    (plan.storage_locals.contains(id) || matches!(ty, c::Type::RecordRef { .. }))
                        .then_some(Address {
                            local: *id,
                            field: None,
                            ty,
                        }),
                )
            }
            l::PlaceKind::Projection(base, l::Projection::Deref) => {
                let Some(mut address) = self.storage_address(base)? else {
                    return Err("storage dereference requires checked reference".into());
                };
                if address.field.is_some() {
                    return Err("nested storage dereference refused".into());
                }
                let c::Type::RecordRef { record, .. } = address.ty else {
                    return Err("storage dereference requires reference".into());
                };
                if ty != c::Type::Record(record) {
                    return Err("storage pointee annotation mismatch".into());
                }
                address.ty = ty;
                Ok(Some(address))
            }
            l::PlaceKind::Projection(base, l::Projection::Field(None, field)) => {
                let Some(mut address) = self.storage_address(base)? else {
                    return Ok(None);
                };
                let c::Type::Record(record) = address.ty else {
                    return Err("storage field requires record".into());
                };
                if address.field.is_some()
                    || self.records.layouts[record.0]
                        .fields
                        .get(*field)
                        .map(|f| f.ty)
                        != Some(ty)
                {
                    return Err("storage field annotation mismatch".into());
                }
                address.field = Some(*field);
                address.ty = ty;
                Ok(Some(address))
            }
            _ => Ok(None),
        }
    }
    // Type-only adapters validate source places/capabilities without live heap
    // operations. Actual initializedness and alias state remain separate.
    fn storage_base(&self, local: l::Id) -> Result<(c::RecordId, c::RecordAccess)> {
        match self.locals.get(&local).copied() {
            Some(c::Type::RecordRef { record, access }) => Ok((record, access)),
            Some(c::Type::Record(record))
                if self
                    .storage_plan
                    .is_some_and(|p| p.storage_locals.contains(&local)) =>
            {
                Ok((record, c::RecordAccess::ReadWrite))
            }
            _ => Err("storage place lacks planned record capability".into()),
        }
    }
    fn storage_type_read(&mut self, p: &l::Place) -> Result<Option<(c::ValueId, c::Type)>> {
        let Some(address) = self.storage_address(p)? else {
            return Ok(None);
        };
        self.storage_base(address.local)?;
        if address.field.is_none() && !matches!(address.ty, c::Type::RecordRef { .. }) {
            return Err("whole storage value requires explicit snapshot".into());
        }
        Ok(Some((self.fresh(), address.ty)))
    }
    fn storage_type_write(
        &mut self,
        p: &l::Place,
        value: c::ValueId,
        ty: c::Type,
        environment: &mut Env,
    ) -> Result<bool> {
        let Some(address) = self.storage_address(p)? else {
            return Ok(false);
        };
        if address.ty != ty {
            return Err("storage assignment type mismatch".into());
        }
        let (_, access) = self.storage_base(address.local)?;
        if address.field.is_some() {
            if access != c::RecordAccess::ReadWrite {
                return Err("storage write requires writable handle".into());
            }
        } else {
            let binding = match ty {
                c::Type::Record(record) => (
                    self.fresh(),
                    c::Type::RecordRef {
                        record,
                        access: c::RecordAccess::ReadWrite,
                    },
                ),
                c::Type::RecordRef { .. } => (value, ty),
                _ => return Err("unsupported storage binding".into()),
            };
            environment.insert(address.local, binding);
        }
        Ok(true)
    }
    fn storage_type_borrow(&mut self, borrow: &l::Borrow) -> Result<(c::ValueId, c::Type)> {
        crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
        let address = self
            .storage_address(&borrow.place)?
            .ok_or("borrow requires planned record storage")?;
        if address.field.is_some() {
            return Err("nested storage borrow refused".into());
        }
        let c::Type::Record(record) = address.ty else {
            return Err("storage borrow requires record pointee".into());
        };
        let (actual, capability) = self.storage_base(address.local)?;
        if actual != record {
            return Err("storage pointee annotation mismatch".into());
        }
        let access = match borrow.kind {
            l::BorrowKind::Shared => c::RecordAccess::ReadOnly,
            l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut
                if capability == c::RecordAccess::ReadWrite =>
            {
                c::RecordAccess::ReadWrite
            }
            _ => return Err("borrow cannot upgrade read-only access".into()),
        };
        Ok((self.fresh(), c::Type::RecordRef { record, access }))
    }
    pub(super) fn storage_read(
        &mut self,
        p: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<Option<(c::ValueId, c::Type)>> {
        if self.type_only {
            return self.storage_type_read(p);
        }
        let Some(address) = self.storage_address(p)? else {
            return Ok(None);
        };
        let &(value, actual) = env
            .get(&address.local)
            .ok_or("uninitialized storage local")?;
        if !matches!(actual, c::Type::RecordRef { .. }) {
            return Err("storage local lacks stable handle".into());
        }
        if let Some(field) = address.field {
            return Ok(Some((
                self.push(
                    c::Operation::RecordRead {
                        record: value,
                        field,
                    },
                    out,
                ),
                address.ty,
            )));
        }
        if !matches!(address.ty, c::Type::RecordRef { .. }) {
            return Err("whole storage value requires explicit snapshot".into());
        }
        Ok(Some((value, actual)))
    }
    pub(super) fn storage_write(
        &mut self,
        p: &l::Place,
        value: c::ValueId,
        ty: c::Type,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        if self.type_only {
            return self.storage_type_write(p, value, ty, env);
        }
        let Some(address) = self.storage_address(p)? else {
            return Ok(false);
        };
        if address.ty != ty {
            return Err("storage assignment type mismatch".into());
        }
        if let Some(field) = address.field {
            let &(record, actual) = env
                .get(&address.local)
                .ok_or("storage field requires initialized base")?;
            if !matches!(
                actual,
                c::Type::RecordRef {
                    access: c::RecordAccess::ReadWrite,
                    ..
                }
            ) {
                return Err("storage write requires writable handle".into());
            }
            self.push(
                c::Operation::RecordWrite {
                    record,
                    field,
                    value,
                },
                out,
            );
            return Ok(true);
        }
        if let c::Type::Record(record) = ty {
            if env.contains_key(&address.local) {
                return Err("replacement of borrowed record refused".into());
            }
            let handle = self.push(
                c::Operation::RecordAllocate {
                    value,
                    access: c::RecordAccess::ReadWrite,
                },
                out,
            );
            env.insert(
                address.local,
                (
                    handle,
                    c::Type::RecordRef {
                        record,
                        access: c::RecordAccess::ReadWrite,
                    },
                ),
            );
        } else if matches!(ty, c::Type::RecordRef { .. }) {
            env.insert(address.local, (value, ty));
        } else {
            return Err("unsupported storage binding".into());
        }
        Ok(true)
    }
    pub(super) fn storage_borrow(
        &mut self,
        borrow: &l::Borrow,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        if self.type_only {
            return self.storage_type_borrow(borrow);
        }
        crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
        let address = self
            .storage_address(&borrow.place)?
            .ok_or("borrow requires planned record storage")?;
        if address.field.is_some() {
            return Err("nested storage borrow refused".into());
        }
        let &(value, ty) = env
            .get(&address.local)
            .ok_or("borrow requires initialized storage")?;
        let c::Type::RecordRef { record, access } = ty else {
            return Err("borrow requires stable handle".into());
        };
        match borrow.kind {
            l::BorrowKind::Shared => Ok((
                self.push(c::Operation::RecordShare(value), out),
                c::Type::RecordRef {
                    record,
                    access: c::RecordAccess::ReadOnly,
                },
            )),
            l::BorrowKind::Mut | l::BorrowKind::TwoPhaseMut
                if access == c::RecordAccess::ReadWrite =>
            {
                Ok((value, ty))
            }
            _ => Err("borrow cannot upgrade read-only access".into()),
        }
    }
    pub(super) fn storage_fake_read(&self, p: &l::Place, env: &Env) -> Result<bool> {
        let Some(address) = self.storage_address(p)? else {
            return Ok(false);
        };
        if !env.contains_key(&address.local) {
            return Err("fake read requires initialized storage".into());
        }
        Ok(true)
    }
}
