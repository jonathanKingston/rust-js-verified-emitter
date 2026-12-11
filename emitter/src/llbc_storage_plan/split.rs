//! Separate a hosted prelude from a closed, straight-line storage suffix.
//! Every owner and loan in the suffix must be created and checked afresh.
use super::*;

pub(crate) fn start(
    body: &l::StructuredBody,
    owned_records: &BTreeSet<l::Id>,
) -> Result<Option<usize>> {
    for (index, statement) in body.body.statements.iter().enumerate() {
        let l::StatementKind::Assign(_, l::Rvalue::Ref(borrow)) = &statement.kind else {
            continue;
        };
        let mut source = &borrow.place;
        while let l::PlaceKind::Projection(base, l::Projection::Field(None, _)) = &source.kind {
            source = base;
        }
        let (l::PlaceKind::Local(owner), l::Type::Adt(record)) = (&source.kind, source.ty.get())
        else {
            continue;
        };
        if record.builtin.is_some() || !owned_records.contains(&record.id) {
            continue;
        }
        return body.body.statements[..index].iter().rposition(|statement|
            matches!(statement.kind, l::StatementKind::StorageLive(id) if id == *owner))
            .map(Some).ok_or_else(|| "mixed storage requires a fresh private owner in the suffix".into());
    }
    Ok(None)
}

fn local_mentions(raw: &Value, locals: &mut BTreeSet<l::Id>, storage_markers: bool) {
    let keys: &[&str] = if storage_markers {
        &["Local", "StorageLive", "StorageDead"]
    } else {
        &["Local"]
    };
    match raw {
        Value::Object(entries) => {
            if let Some(id) = keys
                .iter()
                .find_map(|key| entries.get(*key).and_then(Value::as_u64))
                .and_then(|id| l::Id::try_from(id).ok())
            {
                locals.insert(id);
            }
            for value in entries.values() {
                local_mentions(value, locals, storage_markers);
            }
        }
        Value::Array(values) => values
            .iter()
            .for_each(|value| local_mentions(value, locals, storage_markers)),
        _ => {}
    }
}

pub(super) struct Scope<'a> {
    pub(super) statements: &'a [l::Statement],
    pub(super) offset: usize,
    pub(super) fallthrough: bool,
    pub(super) locals: BTreeMap<l::Id, Shape>,
    pub(super) inputs: BTreeSet<l::Id>,
    pub(super) field_types: FieldTypes<'a>,
}

impl<'a> Scope<'a> {
    pub(super) fn for_body(
        body: &'a l::StructuredBody,
        raw: &Value,
        start: Option<usize>,
        wire_records: &BTreeSet<l::Id>,
        field_types: FieldTypes<'a>,
        hosted_text: Option<&HostedTextSuffix>,
        erased_panic_locals: &BTreeSet<l::Id>,
    ) -> Result<Self> {
        let start = start.or_else(|| hosted_text.map(|proof| proof.start));
        let mut inputs: BTreeSet<_> = (1..=body.locals.arg_count).collect();
        let mut selected = None;
        let offset = start.unwrap_or(0);
        if start.is_some() {
            let originals = raw
                .pointer("/Structured/body/statements")
                .and_then(Value::as_array)
                .ok_or("mixed storage requires original statement inventory")?;
            if originals.len() != body.body.statements.len()
                || offset == 0
                || offset >= originals.len()
            {
                return Err("mixed storage requires an exact nonempty suffix".into());
            }
            let mut prefix = BTreeSet::new();
            let mut active_suffix = BTreeSet::new();
            let mut transferred = BTreeSet::new();
            let mut suffix: BTreeSet<_> = (0..=body.locals.arg_count).collect();
            for statement in &originals[..offset] {
                local_mentions(&statement["kind"], &mut prefix, false);
            }
            for (position, statement) in (offset..).zip(&originals[offset..]) {
                if hosted_text.is_some_and(|proof| proof.ignored.contains(&position)) {
                    continue;
                }
                let kind = &statement["kind"];
                if hosted_text.is_some_and(|proof| proof.call == position) {
                    for key in ["call", "dest"] {
                        local_mentions(&kind["Call"][key], &mut suffix, true);
                        local_mentions(&kind["Call"][key], &mut active_suffix, false);
                    }
                } else {
                    local_mentions(kind, &mut suffix, true);
                    local_mentions(kind, &mut active_suffix, false);
                }
            }
            for local in &body.locals.locals {
                if prefix.contains(&local.index) && active_suffix.contains(&local.index) {
                    let owned_value = match shaped(local.ty.get(), field_types) {
                        Ok(Shape::Bool | Shape::U32) => true,
                        Ok(Shape::Enum(_))
                            if hosted_text.is_some_and(|proof| proof.enum_value == local.index) =>
                        {
                            true
                        }
                        Ok(Shape::Record(id))
                            if !wire_records.contains(&id)
                                && !body.body.statements[offset..].iter().any(|statement| {
                                    matches!(statement.kind, l::StatementKind::StorageLive(id)
                                    if id == local.index)
                                }) =>
                        {
                            transferred.insert(local.index);
                            true
                        }
                        _ => false,
                    };
                    if !owned_value || local.index == 0 {
                        return Err("mixed storage requires an owned value from the prelude".into());
                    }
                    // Core checks initialization on every incoming path. A record
                    // can cross only by value, without a storage capability.
                    inputs.insert(local.index);
                }
            }
            transfer::validate(
                &body.body.statements[..offset],
                body,
                wire_records,
                &transferred,
            )?;
            selected = Some(suffix);
        }
        let mut locals = BTreeMap::new();
        let mut indices = BTreeSet::new();
        for local in &body.locals.locals {
            if !indices.insert(local.index) {
                return Err("duplicate local".into());
            }
            if erased_panic_locals.contains(&local.index) {
                continue;
            }
            if selected
                .as_ref()
                .is_none_or(|selected| selected.contains(&local.index))
            {
                locals.insert(local.index, shaped(local.ty.get(), field_types)?);
            }
        }
        Ok(Self {
            statements: &body.body.statements[offset..],
            offset,
            fallthrough: false,
            locals,
            inputs,
            field_types,
        })
    }
    pub(super) fn shape(&self, ty: &l::Type) -> Result<Shape> {
        shaped(ty, self.field_types)
    }
}
