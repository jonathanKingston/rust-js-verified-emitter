//! Storage adaptations within the existing LLBC lowerer. Plans are mandatory.
use super::*;
/// Discovery permits region arguments; strict source planning validates them
/// before any reference-bearing body is lowered. Pure calls retain direct_call.
pub(crate) fn discover_call(call: &l::CallStatement, elidable_cleanup: bool) -> Result<l::Id> {
    let l::Function::Regular(reference) = &call.call.func;
    if reference
        .generics
        .iter()
        .any(|(k, v)| k != "regions" && !v.is_empty())
    {
        return Err("storage call refuses non-region generics".into());
    }
    let l::FunctionKind::Fun(id) = reference.kind;
    if elidable_cleanup {
        return Ok(id);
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
    Ok(id)
}
struct Address {
    local: l::Id,
    fields: Vec<usize>,
    ty: c::Type,
}
impl Lower<'_> {
    pub(super) fn local_value_type(&self, local: l::Id) -> c::Type {
        let declared = self.locals[&local];
        if let c::Type::Record(record) = declared
            && self
                .storage_plan
                .is_some_and(|plan| plan.storage_locals.contains(&local))
        {
            return c::Type::RecordRef {
                record,
                access: c::RecordAccess::ReadWrite,
            };
        }
        declared
    }

    fn storage_address(&self, p: &l::Place) -> Result<Option<Address>> {
        let Some(plan) = self.storage_plan else {
            return Ok(None);
        };
        // A witnessed shared String loan has an immutable value carrier.
        // The ordinary place path checks its original reference annotation.
        if matches!(p.kind, l::PlaceKind::Local(id) if self.text_views.loans.contains(&id)
            || self.vector_loans.private.vector_loans.contains(&id)
            || self.vector_loans.private.element(id)
            || (self.records.owned_traversal.is_some()
                && (self.vector_loans.locals.contains(&id) || self.vector_loans.index.element_type(id).is_some())))
        {
            return Ok(None);
        }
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
                            fields: vec![],
                            ty,
                        }),
                )
            }
            l::PlaceKind::Projection(base, l::Projection::Deref) => {
                let Some(mut address) = self.storage_address(base)? else {
                    return Ok(None);
                };
                if !address.fields.is_empty() {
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
                if self.records.layouts[record.0]
                    .fields
                    .get(*field)
                    .map(|f| f.ty)
                    != Some(ty)
                {
                    return Err("storage field annotation mismatch".into());
                }
                address.fields.push(*field);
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
        if matches!(address.ty, c::Type::Record(_)) {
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
        if !address.fields.is_empty() {
            if matches!(ty, c::Type::Record(_)) {
                return Err("projected whole-record replacement refused".into());
            }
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
        let c::Type::Record(record) = address.ty else {
            return Err("storage borrow requires record pointee".into());
        };
        let (_, capability) = self.storage_base(address.local)?;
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
    fn project_storage(
        &mut self,
        mut value: c::ValueId,
        actual: c::Type,
        fields: &[usize],
        out: &mut Vec<c::Instruction>,
    ) -> Result<(c::ValueId, c::Type)> {
        let c::Type::RecordRef { mut record, access } = actual else {
            return Err("storage local lacks stable handle".into());
        };
        for &field in fields {
            let Some(c::Type::Record(child)) = self.records.layouts[record.0]
                .fields
                .get(field)
                .map(|field| field.ty)
            else {
                return Err("storage projection requires a record field".into());
            };
            value = self.push(
                c::Operation::RecordProject {
                    record: value,
                    field,
                },
                out,
            );
            record = child;
        }
        Ok((value, c::Type::RecordRef { record, access }))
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
        if let Some((&field, prefix)) = address.fields.split_last() {
            if matches!(address.ty, c::Type::Record(_)) {
                return Err("whole storage value requires explicit snapshot".into());
            }
            let (record, _) = self.project_storage(value, actual, prefix, out)?;
            return Ok(Some((
                self.push(c::Operation::RecordRead { record, field }, out),
                address.ty,
            )));
        }
        if !matches!(address.ty, c::Type::RecordRef { .. }) {
            return Err("whole storage value requires explicit snapshot".into());
        }
        Ok(Some((value, actual)))
    }
    pub(super) fn storage_owned_return(
        &mut self,
        destination: &l::Place,
        rvalue: &l::Rvalue,
        env: &mut Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<bool> {
        // The split forbids carrying local 0 from the prelude. The checked
        // suffix admits only this terminal assignment to local 0.
        let Some(exit) = self.storage_plan.and_then(|plan| plan.owned_return) else {
            return Ok(false);
        };
        let l::Rvalue::Use(l::Operand::Move(source), mode) = rvalue else {
            return Ok(false);
        };
        if !matches!(destination.kind, l::PlaceKind::Local(0))
            || !matches!(source.kind, l::PlaceKind::Local(id) if id == exit.owner)
        {
            return Ok(false);
        }
        let (record, access) = self.storage_base(exit.owner)?;
        let ty = c::Type::Record(record);
        if mode != "Yes" || self.locate(source)?.2 != ty || self.locate(destination)?.2 != ty {
            return Err("owned storage return does not match the checked record type".into());
        }
        let Some((handle, actual)) = env.remove(&exit.owner) else {
            return Err("owned storage return requires an initialized handle".into());
        };
        if actual != (c::Type::RecordRef { record, access }) {
            return Err("owned storage return requires the checked owner handle".into());
        }
        let value = self.push(c::Operation::RecordSnapshot(handle), out);
        self.write_place(destination, value, ty, env, out)?;
        Ok(true)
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
        if let Some((&field, prefix)) = address.fields.split_last() {
            if matches!(ty, c::Type::Record(_)) {
                return Err("projected whole-record replacement refused".into());
            }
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
            let (record, _) = self.project_storage(record, actual, prefix, out)?;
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
        if let l::PlaceKind::Local(local) = borrow.place.kind
            && self
                .storage_plan
                .is_some_and(|plan| plan.readonly_payloads.contains(&local))
        {
            crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
            if !matches!(borrow.kind, l::BorrowKind::Shared) {
                return Err("owned Option payload requires a checked shared loan".into());
            }
            let (value, ty) = self.read_place(&borrow.place, env, out)?;
            let c::Type::Record(record) = ty else {
                return Err("owned Option payload requires its nominal record".into());
            };
            let reference = c::Type::RecordRef {
                record,
                access: c::RecordAccess::ReadOnly,
            };
            let result = if self.type_only {
                self.fresh()
            } else {
                self.push(
                    c::Operation::RecordAllocate {
                        value,
                        access: c::RecordAccess::ReadOnly,
                    },
                    out,
                )
            };
            return Ok((result, reference));
        }
        if self.type_only {
            return self.storage_type_borrow(borrow);
        }
        crate::llbc_storage_plan::validate_unit_metadata(borrow)?;
        let address = self
            .storage_address(&borrow.place)?
            .ok_or("borrow requires planned record storage")?;
        let &(value, ty) = env
            .get(&address.local)
            .ok_or("borrow requires initialized storage")?;
        let (value, ty) = self.project_storage(value, ty, &address.fields, out)?;
        let c::Type::RecordRef { record, access } = ty else {
            unreachable!("storage projection returns a reference");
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
