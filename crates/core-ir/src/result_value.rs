//! The private value types of the two branches of Rust `Result<T, E>`.
use crate::{EnumId, OptionPayload, RecordId, Type, UInt};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResultPayload {
    Value(OptionPayload),
    Optional(OptionPayload),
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
    Unit,
    Bool,
    UInt(UInt),
    Str,
    String,
    Enum,
    Record,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ResultType {
    kinds: [PayloadKind; 2],
    optional: [bool; 2],
    nominal: [usize; 2],
}

impl ResultType {
    pub fn new(success: ResultPayload, failure: ResultPayload) -> Self {
        let [(ok, ok_optional, ok_id), (err, err_optional, err_id)] =
            [success, failure].map(|branch| {
                let (payload, optional) = match branch {
                    ResultPayload::Value(payload) => (payload, false),
                    ResultPayload::Optional(payload) => (payload, true),
                };
                let (kind, nominal) = match payload {
                    OptionPayload::Unit => (PayloadKind::Unit, 0),
                    OptionPayload::Bool => (PayloadKind::Bool, 0),
                    OptionPayload::UInt(width) => (PayloadKind::UInt(width), 0),
                    OptionPayload::Str => (PayloadKind::Str, 0),
                    OptionPayload::String => (PayloadKind::String, 0),
                    OptionPayload::Enum(id) => (PayloadKind::Enum, id.0),
                    OptionPayload::Record(id) => (PayloadKind::Record, id.0),
                };
                (kind, optional, nominal)
            });
        Self {
            kinds: [ok, err],
            optional: [ok_optional, err_optional],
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
            PayloadKind::Bool => OptionPayload::Bool,
            PayloadKind::UInt(width) => OptionPayload::UInt(width),
            PayloadKind::Str => OptionPayload::Str,
            PayloadKind::String => OptionPayload::String,
            PayloadKind::Enum => OptionPayload::Enum(EnumId(self.nominal[side])),
            PayloadKind::Record => OptionPayload::Record(RecordId(self.nominal[side])),
        };
        if self.optional[side] {
            Type::Option(payload)
        } else {
            payload.ty()
        }
    }
}
