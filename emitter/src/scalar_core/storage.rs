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
    pub(super) fn storage_read(
        &mut self,
        p: &l::Place,
        env: &Env,
        out: &mut Vec<c::Instruction>,
    ) -> Result<Option<(c::ValueId, c::Type)>> {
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
/// Reject selected-record trait implementations independently of whether their
/// method declaration survived extraction. Presence is mandatory for this new
/// admission; unrelated pure units retain their old decoding/validation policy.
#[allow(dead_code)] // The legacy CLI never invokes storage-source admission.
pub(crate) fn validate_trait_table(source: &l::Source, records: &RecordContext) -> Result<()> {
    let entries = source
        .translated
        .trait_impls
        .as_deref()
        .ok_or("storage source requires explicit trait implementation metadata")?;
    #[derive(PartialEq)]
    enum Applicability {
        Selected,
        Distinct,
        Variable,
    }
    fn classify(
        ty: &l::Type,
        records: &RecordContext,
        known_types: &std::collections::BTreeSet<l::Id>,
    ) -> Result<Applicability> {
        let children = |values: &[serde_json::Value]| -> Result<bool> {
            let mut selected = false;
            for value in values {
                let ty: l::Untagged<l::Type> = serde_json::from_value(value.clone())
                    .map_err(|_| "malformed trait type argument")?;
                selected |= classify(ty.get(), records, known_types)? == Applicability::Selected;
            }
            Ok(selected)
        };
        Ok(match ty {
            l::Type::TypeVar(value) => {
                let valid = value.as_object().is_some_and(|o| o.len() == 1)
                    && (value
                        .get("Free")
                        .and_then(serde_json::Value::as_u64)
                        .is_some_and(|n| usize::try_from(n).is_ok())
                        || value
                            .get("Bound")
                            .and_then(serde_json::Value::as_array)
                            .is_some_and(|a| {
                                a.len() == 2
                                    && a.iter().all(|n| {
                                        n.as_u64().is_some_and(|n| usize::try_from(n).is_ok())
                                    })
                            }));
                if !valid {
                    return Err("unknown trait type-variable identity".into());
                }
                Applicability::Variable
            }
            l::Type::Scalar(l::Scalar::Bool) => Applicability::Distinct,
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Unsigned(width)))
                if ["U8", "U16", "U32", "U64", "U128", "Usize"].contains(&width.as_str()) =>
            {
                Applicability::Distinct
            }
            l::Type::Adt(adt) => {
                if adt.builtin.is_none() && !known_types.contains(&adt.id) {
                    return Err("unknown nominal trait type argument".into());
                }
                if adt.builtin.as_deref().is_some_and(|b| b != "Tuple")
                    || adt.generics.keys().any(|k| {
                        !["types", "regions", "const_generics", "trait_refs"].contains(&k.as_str())
                    })
                {
                    return Err("unknown trait ADT argument shape".into());
                }
                let nested = children(adt.generics.get("types").map_or(&[], Vec::as_slice))?;
                if records.ids.contains_key(&adt.id) && adt.builtin.is_none() || nested {
                    Applicability::Selected
                } else {
                    Applicability::Distinct
                }
            }
            l::Type::Ref(_, inner, _) | l::Type::Array(inner, ..) | l::Type::Slice(inner, _) => {
                if classify(inner.get(), records, known_types)? == Applicability::Selected {
                    Applicability::Selected
                } else {
                    Applicability::Distinct
                }
            }
            _ => return Err("unknown or opaque trait type argument".into()),
        })
    }
    let known_types: std::collections::BTreeSet<_> = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .map(|t| t.def_id)
        .collect();
    let mut identities = std::collections::BTreeSet::new();
    for entry in entries.iter().filter(|e| !e.is_null()) {
        let id = entry
            .get("def_id")
            .and_then(serde_json::Value::as_u64)
            .ok_or("malformed trait implementation identity")?;
        if !identities.insert(id) {
            return Err("duplicate trait implementation identity".into());
        }
        let meta: l::ItemMeta = serde_json::from_value(
            entry
                .get("item_meta")
                .cloned()
                .ok_or("missing trait implementation metadata")?,
        )
        .map_err(|_| "malformed trait implementation metadata")?;
        if entry.get("src") != Some(&serde_json::Value::String("Normal".into()))
            || !entry
                .get("methods")
                .is_some_and(serde_json::Value::is_array)
        {
            return Err(
                "storage refuses unknown trait implementation source/method metadata".into(),
            );
        }
        let trait_ref: l::TraitReference = serde_json::from_value(
            entry
                .get("impl_trait")
                .cloned()
                .ok_or("missing implemented trait")?,
        )
        .map_err(|_| "malformed implemented trait")?;
        if !trait_ref.generics.contains_key("types")
            || trait_ref.generics.keys().any(|k| {
                !["types", "regions", "const_generics", "trait_refs"].contains(&k.as_str())
            })
        {
            return Err("storage refuses unknown trait argument metadata".into());
        }
        let arguments = trait_ref
            .generics
            .get("types")
            .ok_or("missing trait Self argument")?;
        if arguments.is_empty() {
            return Err("missing trait Self argument".into());
        }
        for (position, argument) in arguments.iter().enumerate() {
            let ty: l::Untagged<l::Type> = serde_json::from_value(argument.clone())
                .map_err(|_| "malformed trait type argument")?;
            let applicability = classify(ty.get(), records, &known_types)?;
            if applicability == Applicability::Selected {
                return Err(
                    "trait/destructor implementations on storage records require separate lowering"
                        .into(),
                );
            }
            if position == 0 && applicability == Applicability::Variable {
                return Err("opaque trait Self may apply to storage record".into());
            }
        }
        if meta.is_local {
            let generics: l::Generics = serde_json::from_value(
                entry
                    .get("generics")
                    .cloned()
                    .ok_or("missing local trait generics")?,
            )
            .map_err(|_| "malformed local trait generics")?;
            if generics.values().any(|v| !v.is_empty()) {
                return Err("generic local trait implementation may cover storage records".into());
            }
        }
    }
    Ok(())
}
