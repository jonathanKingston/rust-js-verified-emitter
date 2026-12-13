//! The private value types of the two branches of Rust `Result<T, E>`.
use crate::{EnumId, OptionPayload, RecordId, Type, UInt};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultPayload {
    Value(OptionPayload),
    Optional(OptionPayload),
    OptionalRecord(RecordId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultArm {
    Ok,
    Err,
}

// Each branch needs one nominal index at most. Store both indices separately
// from the small tags so a pair of nested enums does not widen all Core types.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PayloadKind {
    OptionalString,
    Unit,
    I32,
    F64,
    Bool,
    UInt(UInt),
    Str,
    String,
    Enum,
    Record,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PayloadMode {
    Value,
    Option,
    OptionalRecord,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResultType {
    kinds: [PayloadKind; 2],
    modes: [PayloadMode; 2],
    nominal: [usize; 2],
}

impl ResultType {
    pub fn new(success: ResultPayload, failure: ResultPayload) -> Self {
        let [(ok, ok_mode, ok_id), (err, err_mode, err_id)] = [success, failure].map(|branch| {
            let (payload, mode) = match branch {
                ResultPayload::Value(payload) => (payload, PayloadMode::Value),
                ResultPayload::Optional(payload) => (payload, PayloadMode::Option),
                ResultPayload::OptionalRecord(record) => {
                    (OptionPayload::Record(record), PayloadMode::OptionalRecord)
                }
            };
            let (kind, nominal) = match payload {
                OptionPayload::Unit => (PayloadKind::Unit, 0),
                OptionPayload::I32 => (PayloadKind::I32, 0),
                OptionPayload::F64 => (PayloadKind::F64, 0),
                OptionPayload::Bool => (PayloadKind::Bool, 0),
                OptionPayload::UInt(width) => (PayloadKind::UInt(width), 0),
                OptionPayload::Str => (PayloadKind::Str, 0),
                OptionPayload::String => (PayloadKind::String, 0),
                OptionPayload::OptionalString => (PayloadKind::OptionalString, 0),
                OptionPayload::Enum(id) => (PayloadKind::Enum, id.0),
                OptionPayload::Record(id) => (PayloadKind::Record, id.0),
            };
            (kind, mode, nominal)
        });
        Self {
            kinds: [ok, err],
            modes: [ok_mode, err_mode],
            nominal: [ok_id, err_id],
        }
    }

    pub fn payload(self, arm: ResultArm) -> Type {
        let side = match arm {
            ResultArm::Ok => 0,
            ResultArm::Err => 1,
        };
        let payload = match self.kinds[side] {
            PayloadKind::Unit => OptionPayload::Unit,
            PayloadKind::I32 => OptionPayload::I32,
            PayloadKind::F64 => OptionPayload::F64,
            PayloadKind::Bool => OptionPayload::Bool,
            PayloadKind::UInt(width) => OptionPayload::UInt(width),
            PayloadKind::Str => OptionPayload::Str,
            PayloadKind::String => OptionPayload::String,
            PayloadKind::OptionalString => OptionPayload::OptionalString,
            PayloadKind::Enum => OptionPayload::Enum(EnumId(self.nominal[side])),
            PayloadKind::Record => OptionPayload::Record(RecordId(self.nominal[side])),
        };
        match self.modes[side] {
            PayloadMode::Value => payload.ty(),
            PayloadMode::Option => Type::Option(payload),
            PayloadMode::OptionalRecord => Type::OptionalRecord(RecordId(self.nominal[side])),
        }
    }
}
