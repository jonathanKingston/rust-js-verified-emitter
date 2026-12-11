//! Checked LLBC Option<Record> constructors and immediate Some payload binding.
use super::{Lower, RecordContext, Result, c, l};
use crate::option_bindings::{NONE_TAG, SOME_TAG};

impl RecordContext<'_> {
    pub(crate) fn is_optional(&self, adt: &l::Adt) -> bool {
        self.option_declaration
            .is_some_and(|declaration| declaration.def_id == adt.id)
    }

    pub(crate) fn optional_payload(&self, adt: &l::Adt) -> Result<Option<l::Untagged<l::Type>>> {
        let Some(declaration) = self.option_declaration.filter(|decl| decl.def_id == adt.id) else {
            return Ok(None);
        };
        l::option_schema::payload(declaration, adt)
    }

    /// A non-record `Option<T>` lowers to Core's general Option. Record
    /// payloads keep their established optional-record carriers.
    pub(crate) fn general_option(&self, adt: &l::Adt) -> Result<Option<c::OptionPayload>> {
        let Some(payload) = self.optional_payload(adt)? else {
            return Ok(None);
        };
        if let l::Type::Adt(inner) = payload.get()
            && !super::unit_adt(inner)
            && !self.owned_text.is_string(payload.get())
            && self.enums.layout(inner)?.is_none()
        {
            return Ok(None);
        }
        let ty = self.ty(payload.get())?;
        c::OptionPayload::of(ty)
            .filter(|payload| *payload != c::OptionPayload::Str)
            .map(Some)
            .ok_or_else(|| "unsupported Option payload type".into())
    }

    /// `Option<T>` is Copy exactly when T is; owned text needs move analysis.
    pub(crate) fn copyable_option(&self, adt: &l::Adt) -> Result<bool> {
        Ok(matches!(
            self.general_option(adt)?,
            Some(
                c::OptionPayload::Unit
                    | c::OptionPayload::Bool
                    | c::OptionPayload::UInt(_)
                    | c::OptionPayload::Enum(_)
            )
        ))
    }

    pub(crate) fn optional_record(&self, adt: &l::Adt) -> Result<c::RecordId> {
        let payload = self
            .optional_payload(adt)?
            .ok_or("missing admitted Option record payload")?;
        let l::Type::Adt(record) = payload.get() else {
            return Err("optional payload must be a nominal record".into());
        };
        self.adt(record)
    }
}

pub(super) struct Match<'a> {
    pub option: &'a l::Place,
    pub option_local: l::Id,
    pub none: &'a l::Block,
    pub some: &'a [l::Statement],
    pub payload: (l::Id, c::Type),
}

impl Lower<'_> {
    pub(super) fn optional_match<'a>(&self, switch: &'a l::Switch) -> Result<Match<'a>> {
        let l::Scrutinee::Discriminant(option) = &switch.data.scrutinee else {
            return Err("optional record requires a discriminant switch".into());
        };
        let l::Type::Adt(adt) = option.ty.get() else {
            return Err("scalar Core refuses discriminant switch".into());
        };
        if !self.records.is_optional(adt) {
            return Err("scalar Core refuses discriminant switch".into());
        }
        let l::PlaceKind::Local(option_local) = option.kind else {
            return Err("optional record matching requires a direct local".into());
        };
        let payload_type = match self.locate(option)?.2 {
            c::Type::OptionalRecord(record) => c::Type::Record(record),
            c::Type::OptionalWireRecord(record) => c::Type::WireRecord(record),
            c::Type::Option(payload) => payload.ty(),
            _ => return Err("optional record match type mismatch".into()),
        };
        let (none, some) = optional_arms(switch, adt)?;
        let binding = some_binding(&switch.branches[some], option_local, adt)?;
        if self.records.ty(binding.payload.ty.get())? != payload_type
            || self.locate(binding.target)?.2 != payload_type
        {
            return Err(BAD_SOME_BINDING.into());
        }
        Ok(Match {
            option,
            option_local,
            none: &switch.branches[none],
            some: binding.rest,
            payload: (binding.destination, payload_type),
        })
    }
}

const BAD_SOME_BINDING: &str = "Some arm requires an immediate move of its nominal record payload";

pub(super) struct SomeBinding<'a> {
    pub destination: l::Id,
    pub target: &'a l::Place,
    pub payload: &'a l::Place,
    pub rest: &'a [l::Statement],
}

pub(super) fn some_binding<'a>(
    block: &'a l::Block,
    option_local: l::Id,
    adt: &l::Adt,
) -> Result<SomeBinding<'a>> {
    let [storage, binding, rest @ ..] = block.statements.as_slice() else {
        return Err(BAD_SOME_BINDING.into());
    };
    let l::StatementKind::StorageLive(destination) = storage.kind else {
        return Err(BAD_SOME_BINDING.into());
    };
    // A scalar payload is Copy, so the binding copies rather than moves it.
    let payload = match &binding.kind {
        l::StatementKind::Assign(target, l::Rvalue::Use(l::Operand::Move(payload), mode)) => {
            (target, payload, mode)
        }
        l::StatementKind::Assign(target, l::Rvalue::Use(l::Operand::Copy(payload, _), mode))
            if matches!(payload.ty.get(), l::Type::Scalar(_)) =>
        {
            (target, payload, mode)
        }
        _ => return Err(BAD_SOME_BINDING.into()),
    };
    let (target, payload, mode) = payload;
    let l::PlaceKind::Projection(source, l::Projection::Field(Some(SOME_TAG), 0)) = &payload.kind
    else {
        return Err(BAD_SOME_BINDING.into());
    };
    if destination == 0
        || destination == option_local
        || mode != "Yes"
        || !matches!(target.kind, l::PlaceKind::Local(id) if id == destination)
        || !matches!(source.kind, l::PlaceKind::Local(id) if id == option_local)
        || !matches!(source.ty.get(), l::Type::Adt(source) if source == adt)
    {
        return Err(BAD_SOME_BINDING.into());
    }
    Ok(SomeBinding {
        destination,
        target,
        payload,
        rest,
    })
}

pub(super) fn optional_arms(switch: &l::Switch, adt: &l::Adt) -> Result<(usize, usize)> {
    if switch.branches.len() != 2
        || switch.data.fallback.is_some()
        || switch.data.branches.len() != 2
    {
        return Err("optional record switch requires two explicit tags".into());
    }
    let mut arms = [None, None];
    for (constant, arm) in &switch.data.branches {
        let constant = constant.get();
        if !matches!(constant.ty.get(),
            l::Type::Scalar(l::Scalar::Integer(l::IntegerType::Signed(width))) if width == "Isize")
        {
            return Err("optional record discriminant requires Isize".into());
        }
        let l::ConstantKind::Discriminant(tagged, variant) = &constant.kind else {
            return Err("optional record switch requires a nominal discriminant".into());
        };
        if tagged != adt || *arm >= 2 || *variant >= 2 || arms[*variant].replace(*arm).is_some() {
            return Err("optional record discriminant identity or arm mismatch".into());
        }
    }
    let (Some(none), Some(some)) = (arms[NONE_TAG], arms[SOME_TAG]) else {
        return Err("optional record switch is missing an arm".into());
    };
    if none == some {
        return Err("optional record switch requires distinct arms".into());
    }
    Ok((none, some))
}
