//! Opt-in external identities and the closed host effects which can observe them.
//! Values carry host tokens. They do not grant access to the private Core heap.
use crate::{
    Comparison, Export, Function, FunctionId, HostCapability, HostCapabilityId, Operation,
    OptionPayload, RecordAccess, RecordId, RecordLayout, Type, UInt, VectorElement,
};
use std::{collections::BTreeSet, fmt};

/// The selected nominal layout and access for an external identity.
/// This tag determines the available effects. The host supplies observations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalType {
    Record {
        record: RecordId,
        access: RecordAccess,
    },
    Vector {
        element: RecordId,
        access: RecordAccess,
    },
    /// An ordinary late property value. The layout identifies a declared
    /// u32 field, while the host owns the unconverted observed value.
    U32Observation { record: RecordId, field: usize },
    /// The original null or wrapper observation, with no new guard.
    OptionalU32Observation { record: RecordId, field: usize },
    /// An unconverted late observation of declared Bool, String or enum data.
    DataObservation { record: RecordId, field: usize },
    /// A fresh array containing detached, ordered data rows.
    DetachedVector { element: RecordId },
}

impl ExternalType {
    pub(crate) fn layout(self) -> RecordId {
        match self {
            Self::Record { record, .. }
            | Self::U32Observation { record, .. }
            | Self::OptionalU32Observation { record, .. }
            | Self::DataObservation { record, .. } => record,
            Self::Vector { element, .. } | Self::DetachedVector { element } => element,
        }
    }
}

/// Identity supplied by the reference host or its approved root caller.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalHandle {
    kind: ExternalType,
    token: u64,
}

impl ExternalHandle {
    pub fn new(kind: ExternalType, token: u64) -> Self {
        Self { kind, token }
    }

    pub fn kind(&self) -> ExternalType {
        self.kind
    }

    pub fn token(&self) -> u64 {
        self.token
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExternalEffect {
    /// A checked host receives one stable private function identity. The
    /// host supplies the live state on dispatch, never at registration.
    /// There is no first-class function value or indirect Core call.
    RegisterEvent {
        constructor: FunctionId,
        target: FunctionId,
        state: RecordId,
        event: RecordId,
        /// A Rust callback must validate the nominal event record after the
        /// state guard and before decoding the single host handle.
        guard_event: bool,
        handle: RecordId,
    },
    /// Materialize a fresh, read-only view of an owned state value before
    /// it is published. Restricted to the matched callback constructor.
    ObserveOwnedState {
        constructor: FunctionId,
        state: RecordId,
    },
    /// Capture the current property value from the writable external root.
    CaptureVector {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    /// Capture the current identity in one nominal record field. Access may
    /// stay the same or become readonly.
    CaptureRecord {
        record: RecordId,
        field: usize,
        parent_access: RecordAccess,
        access: RecordAccess,
    },
    /// Reborrow the same live record with readonly access, with no lookup.
    ShareRecord {
        record: RecordId,
    },
    /// Borrow the same validated readonly root for the checked wire field
    /// and vector operations. No dereference or copy occurs at this step.
    BorrowWireRecord {
        record: RecordId,
    },
    /// Final scalar projection of a consumed record. Unlike an opaque
    /// observation this must check the fresh property value before return.
    FinishU32 {
        record: RecordId,
        field: usize,
    },
    /// Read one fresh word from the writable parameter. Only a closed
    /// straight-line update may turn this observation into a checked u32.
    LoadWord {
        record: RecordId,
        field: usize,
    },
    /// The corresponding checked boolean observation, with the same
    /// single-use and live writable receiver requirements as LoadWord.
    LoadBool {
        record: RecordId,
        field: usize,
    },
    /// Observe or store one i32 or f64 field on the live writable receiver.
    /// Each capability belongs to one instruction of an admitted update.
    LoadNumeric {
        record: RecordId,
        field: usize,
    },
    StoreNumeric {
        record: RecordId,
        field: usize,
    },
    /// Read a word on receiver two in a checked transfer. Its two
    /// subsequent stores target receiver one and then receiver two.
    LoadTransferSource {
        record: RecordId,
        field: usize,
    },
    /// Observe the second, readonly record in a checked scalar field copy.
    /// The result is checked where it is read, after both argument guards.
    LoadCopySource {
        record: RecordId,
        field: usize,
    },
    ReadU32Field {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    ReadDataField {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    /// Test a late Bool field with ordinary JavaScript truthiness.
    TruthyBool {
        record: RecordId,
        field: usize,
    },
    /// Compare a late Bool field with an independently checked Bool.
    EqualsBool {
        record: RecordId,
        field: usize,
    },
    /// Match a late enum field against a declared discriminant.
    MatchesEnum {
        record: RecordId,
        field: usize,
    },
    ReadOptionalU32Field {
        record: RecordId,
        field: usize,
        access: RecordAccess,
    },
    IsNullOptionalU32 {
        record: RecordId,
        field: usize,
    },
    ReadOptionalU32Payload {
        record: RecordId,
        field: usize,
    },
    EqualsU32 {
        record: RecordId,
        field: usize,
    },
    /// Compare scalars at their original representation. At least one
    /// operand is a captured U32 observation, including optional payloads.
    CompareObservedU32 {
        op: Comparison,
    },
    CheckedAddU32 {
        record: RecordId,
        field: usize,
    },
    WriteU32Field {
        record: RecordId,
        field: usize,
    },
    /// Write an independently typed value to the declared external field.
    WriteDataField {
        record: RecordId,
        field: usize,
    },
    /// Construct one nominal element from its declared fields and invoke
    /// the captured vector's native append method. An observed u32 field may
    /// supply another declared u32 field without normalizing its value.
    AppendRecord {
        element: RecordId,
    },
    /// Allocate a fresh staging array of one nominal record type.
    EmptyDetachedVector {
        element: RecordId,
    },
    /// Seal a staged payload as an owned Core record. The target must
    /// validate the complete scalar contents, copy every staged row and
    /// retain no external references. This does not observe live storage.
    OwnDetachedRecord {
        record: RecordId,
    },
    /// Construct an ordered data record and pass it to an authorized checked
    /// owned-record consumer, preserving any staged observations.
    CallDetachedRecord {
        record: RecordId,
        checked_host: HostCapabilityId,
    },
    /// Compare zero with an ordinary observation of a readonly capture's length.
    LengthPositive {
        element: RecordId,
    },
    /// Compare a readonly capture's observed length with its full-width index.
    IndexBelowLength {
        element: RecordId,
    },
    /// Compare a witnessed u32 cursor in its original Number representation.
    IndexU32BelowLength {
        element: RecordId,
    },
    /// Observe this capture's current length, check the original usize, then
    /// read one element identity with the same access as the captured vector.
    IndexRecord {
        element: RecordId,
        access: RecordAccess,
    },
    /// Look up a witnessed u32 cursor without changing its Number representation.
    IndexU32Record {
        element: RecordId,
        access: RecordAccess,
    },
    /// Check a u32 cursor against a detached array's observed length.
    DetachedU32BelowLength {
        element: RecordId,
    },
    /// Check a u32 cursor before reading a detached row identity.
    DetachedU32Record {
        element: RecordId,
    },
    /// Check zero against a writable capture's fresh length, then remove in place.
    RemoveFirst {
        element: RecordId,
    },
    /// Check a u32 cursor against a writable capture's fresh length before
    /// removing exactly that index. Observe the removed row from the result.
    RemoveU32At {
        element: RecordId,
    },
    /// Forward captured data to an authorized scalar host. Its original
    /// checked boundary validates any late value.
    CallObservedPrimitive {
        checked_host: HostCapabilityId,
    },
    /// Observe the removed record's field inside an approved checked host call.
    /// The observed value never becomes a typed Core scalar on its own.
    CallU32Field {
        record: RecordId,
        field: usize,
        checked_host: HostCapabilityId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExternalCapability {
    pub id: HostCapabilityId,
    pub effect: ExternalEffect,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalAbi {
    pub roots: Vec<FunctionId>,
    pub capabilities: Vec<ExternalCapability>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalAbiError {
    NoRoots,
    InvalidRoot(FunctionId),
    InvalidCapability(HostCapabilityId),
}

impl fmt::Display for ExternalAbiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for ExternalAbiError {}

/// The two-argument mutation boundary is only a checked forwarding
/// wrapper. The private worker receives the original receiver and key,
/// followed by a literal mode. Ordinary call, effect, SSA and escape
/// validation is still required for both functions.
fn forwards_indexed_update(root: &Function, functions: &[Function], exports: &[Export]) -> bool {
    let [block] = root.blocks.as_slice() else {
        return false;
    };
    let [(receiver, ty), (key, Type::UInt(UInt::U32))] = block.parameters.as_slice() else {
        return false;
    };
    let [mode, call] = block.instructions.as_slice() else {
        return false;
    };
    let Operation::Call {
        function,
        arguments,
    } = &call.operation
    else {
        return false;
    };
    let Some(worker) = functions.get(function.0) else {
        return false;
    };
    root.parameters.first() == Some(ty)
        && matches!(mode.operation, Operation::Literal(crate::Value::Bool(_)))
        && arguments == &[*receiver, *key, mode.result]
        && matches!(block.terminator, crate::Terminator::Return(id) if id == call.result)
        && !exports.iter().any(|export| export.function == *function)
        && worker.parameters == [*ty, Type::UInt(UInt::U32), Type::Bool]
        && worker.result == Type::Bool
}

impl ExternalAbi {
    /// A consumed input is validated live at entry. Only a chain of readonly
    /// receiver projections ending in a checked scalar may run after that,
    /// or just a unit literal when all that remains is allocation cleanup.
    fn terminal_projection(&self, root: &Function) -> bool {
        let [block] = root.blocks.as_slice() else {
            return false;
        };
        let [(first, receiver)] = block.parameters.as_slice() else {
            return false;
        };
        let Some((last, path)) = block.instructions.split_last() else {
            return false;
        };
        if root.parameters != [*receiver]
            || !matches!(block.terminator, crate::Terminator::Return(id) if id == last.result)
        {
            return false;
        }
        if root.result == Type::Unit {
            return path.is_empty()
                && matches!(last.operation, Operation::Literal(crate::Value::Unit));
        }
        let mut cursor = *first;
        for read in path {
            let Operation::HostCall {
                capability,
                arguments,
            } = &read.operation
            else {
                return false;
            };
            if arguments != &[cursor]
                || !matches!(
                    self.effect(*capability),
                    Some(ExternalEffect::CaptureRecord {
                        parent_access: RecordAccess::ReadOnly,
                        access: RecordAccess::ReadOnly,
                        ..
                    })
                )
            {
                return false;
            }
            cursor = read.result;
        }
        matches!(&last.operation, Operation::HostCall{capability,arguments}
            if arguments == &[cursor] && matches!(self.effect(*capability),Some(ExternalEffect::FinishU32{..})))
    }

    // Core also validates all operand types, definitions and uses. Here
    // exclude indirect effects, observations on aliases and stale returns.
    fn word_update(&self, f: &Function) -> bool {
        let word = Type::UInt(UInt::U32);
        let [b] = f.blocks.as_slice() else {
            return false;
        };
        let Some(&(
            receiver,
            Type::External(ExternalType::Record {
                record,
                access: RecordAccess::ReadWrite,
            }),
        )) = b.parameters.first()
        else {
            return false;
        };
        let Some(last) = b.instructions.last() else {
            return false;
        };
        if !matches!(&b.terminator, crate::Terminator::Return(v) if *v==last.result)
            || !matches!(
                f.parameters.as_slice(),
                [_] | [
                    _,
                    Type::UInt(UInt::U32) | Type::Bool | Type::I32 | Type::F64
                ]
            )
        {
            return false;
        }
        let mut wrote = false;
        for step in &b.instructions {
            match &step.operation {
                Operation::HostCall {
                    capability,
                    arguments,
                } => match self.effect(*capability) {
                    Some(
                        ExternalEffect::LoadWord { record: r, .. }
                        | ExternalEffect::LoadBool { record: r, .. }
                        | ExternalEffect::LoadNumeric { record: r, .. },
                    ) if r == record && arguments.as_slice() == [receiver] => {}
                    Some(
                        ExternalEffect::WriteDataField { record: r, .. }
                        | ExternalEffect::StoreNumeric { record: r, .. },
                    ) if r == record && matches!(arguments.as_slice(),[a,_] if *a==receiver) => {
                        wrote = true
                    }
                    _ => return false,
                },
                Operation::Not(_)
                | Operation::Numeric(crate::Numeric::Float64 {
                    op: crate::Arithmetic::Add,
                    ..
                })
                | Operation::Literal(crate::Value::UInt { ty: UInt::U32, .. })
                | Operation::Binary {
                    ty: UInt::U32,
                    overflow: crate::Overflow::Checked | crate::Overflow::Wrapping,
                    op: crate::Arithmetic::Add,
                    ..
                } => {}
                Operation::Literal(crate::Value::Unit) if step.result == last.result => {}
                _ => return false,
            }
        }
        wrote
            && match last.operation {
                Operation::Literal(crate::Value::Unit) => f.result == Type::Unit,
                Operation::HostCall { capability, .. } => match self.effect(capability) {
                    Some(ExternalEffect::LoadWord { .. }) => f.result == word,
                    Some(ExternalEffect::LoadBool { .. }) => f.result == Type::Bool,
                    Some(ExternalEffect::LoadNumeric { .. }) => {
                        matches!(f.result, Type::I32 | Type::F64)
                    }
                    _ => false,
                },
                _ => false,
            }
    }

    // Both JS arguments use the same nominal guard. They may name the
    // same object. Read only from the second, then write only to the first.
    /// The public JS arguments may alias. Bind *positions*, not merely
    /// types, and retain both writes even when the caller supplied one object.
    fn field_transfer(&self, f: &Function) -> bool {
        let [b] = f.blocks.as_slice() else {
            return false;
        };
        let [(dest, ty), (source, other)] = b.parameters.as_slice() else {
            return false;
        };
        let Type::External(ExternalType::Record {
            record,
            access: RecordAccess::ReadWrite,
        }) = ty
        else {
            return false;
        };
        let [load, first, literal, last, unit] = b.instructions.as_slice() else {
            return false;
        };
        let Operation::HostCall {
            capability,
            arguments,
        } = &load.operation
        else {
            return false;
        };
        let Some(ExternalEffect::LoadTransferSource { record: r, field }) =
            self.effect(*capability)
        else {
            return false;
        };
        let store = |op: &Operation, args: [crate::ValueId; 2], same: bool| {
            matches!(op, Operation::HostCall { capability, arguments }
                if arguments.as_slice() == args
                && matches!(self.effect(*capability),
                    Some(ExternalEffect::WriteDataField {record: dst, field: index})
                    if dst==r && (!same || index==field)))
        };
        ty == other
            && *record == r
            && f.result == Type::Unit
            && arguments.as_slice() == [*source]
            && store(&first.operation, [*dest, load.result], false)
            && matches!(
                literal.operation,
                Operation::Literal(crate::Value::UInt { ty: UInt::U32, .. })
            )
            && store(&last.operation, [*source, literal.result], true)
            && matches!(unit.operation, Operation::Literal(crate::Value::Unit))
            && matches!(b.terminator, crate::Terminator::Return(v) if v==unit.result)
    }

    fn text_replacement(&self, f: &Function) -> bool {
        let [b] = f.blocks.as_slice() else {
            return false;
        };
        let [
            (
                dest,
                Type::External(ExternalType::Record {
                    record,
                    access: RecordAccess::ReadWrite,
                }),
            ),
            (input, Type::Str),
        ] = b.parameters.as_slice()
        else {
            return false;
        };
        let [own, write] = b.instructions.as_slice() else {
            return false;
        };
        matches!(own.operation,Operation::StringFromStr(v) if v==*input)
            && matches!(&write.operation, Operation::HostCall{capability,arguments}
                if arguments.as_slice()==[*dest,own.result]
                && matches!(self.effect(*capability),Some(ExternalEffect::WriteDataField{record:r,..}) if r==*record))
            && matches!(b.terminator,crate::Terminator::Return(v) if v==write.result)
    }

    fn field_copy(&self, f: &Function) -> bool {
        let [b] = f.blocks.as_slice() else {
            return false;
        };
        let [
            (
                dest,
                Type::External(ExternalType::Record {
                    record,
                    access: RecordAccess::ReadWrite,
                }),
            ),
            (
                source,
                Type::External(ExternalType::Record {
                    record: other,
                    access: RecordAccess::ReadOnly,
                }),
            ),
        ] = b.parameters.as_slice()
        else {
            return false;
        };
        let [load, store, unit] = b.instructions.as_slice() else {
            return false;
        };
        record == other
            && f.result == Type::Unit
            && matches!(&load.operation,Operation::HostCall{capability,arguments}
                if arguments.as_slice()==[*source]
                && matches!(self.effect(*capability),Some(ExternalEffect::LoadCopySource{record:r,..}) if r==*record))
            && matches!(&store.operation,Operation::HostCall{capability,arguments}
                if arguments.as_slice()==[*dest,load.result]
                && matches!(self.effect(*capability),Some(ExternalEffect::WriteDataField{record:r,..}) if r==*record))
            && matches!(unit.operation, Operation::Literal(crate::Value::Unit))
            && matches!(b.terminator,crate::Terminator::Return(v) if v==unit.result)
    }

    pub fn effect(&self, id: HostCapabilityId) -> Option<ExternalEffect> {
        self.capabilities
            .iter()
            .find(|entry| entry.id == id)
            .map(|entry| entry.effect)
    }

    /// A checked external root can pass a live capability to a private
    /// function expecting that capability. Public entry wrappers still guard
    /// their arguments, so an internal call cannot bypass a public wrapper.
    pub(crate) fn private_functions(
        &self,
        functions: &[Function],
        exports: &[Export],
    ) -> BTreeSet<usize> {
        let public: BTreeSet<_> = exports.iter().map(|export| export.function.0).collect();
        let mut private = BTreeSet::new();
        let mut pending: Vec<_> = self.roots.iter().map(|root| root.0).collect();
        for capability in &self.capabilities {
            if let ExternalEffect::ObserveOwnedState { constructor, .. } = capability.effect {
                pending.push(constructor.0);
            }
            if let ExternalEffect::RegisterEvent { target, .. } = capability.effect
                && private.insert(target.0)
            {
                pending.push(target.0);
            }
        }
        while let Some(index) = pending.pop() {
            for operation in functions[index].blocks.iter().flat_map(|block| {
                block
                    .instructions
                    .iter()
                    .map(|instruction| &instruction.operation)
            }) {
                let Operation::Call { function, .. } = operation else {
                    continue;
                };
                if !public.contains(&function.0)
                    && functions.get(function.0).is_some_and(|callee| {
                        callee
                            .parameters
                            .iter()
                            .any(|ty| matches!(ty, Type::External(_)))
                    })
                    && private.insert(function.0)
                {
                    pending.push(function.0);
                }
            }
        }
        private
    }

    pub(crate) fn observes_owned_state(&self, function: FunctionId) -> bool {
        self.capabilities.iter().any(|entry| {
            matches!(entry.effect,
            ExternalEffect::ObserveOwnedState{constructor,..} if constructor==function)
        })
    }

    pub(crate) fn validate(
        &self,
        functions: &[Function],
        exports: &[Export],
        records: &[RecordLayout],
        hosts: &[HostCapability],
    ) -> Result<(), ExternalAbiError> {
        if self.roots.is_empty()
            && !self
                .capabilities
                .iter()
                .any(|c| matches!(c.effect, ExternalEffect::RegisterEvent { .. }))
        {
            return Err(ExternalAbiError::NoRoots);
        }
        let mut roots = BTreeSet::new();
        for &id in &self.roots {
            let function = functions
                .get(id.0)
                .ok_or(ExternalAbiError::InvalidRoot(id))?;
            if let ([Type::Str], Type::Option(OptionPayload::Record(output))) =
                (function.parameters.as_slice(), function.result)
            {
                if records.get(output.0).is_none()
                    || !roots.insert(id.0)
                    || !exports.iter().any(|export| export.function == id)
                {
                    return Err(ExternalAbiError::InvalidRoot(id));
                }
                continue;
            }
            let [
                Type::External(ExternalType::Record { record, access }),
                scalars @ ..,
            ] = function.parameters.as_slice()
            else {
                return Err(ExternalAbiError::InvalidRoot(id));
            };
            // A readonly receiver cannot let a live identity escape.
            let admitted = match (access, function.result) {
                (RecordAccess::ReadOnly, Type::Record(_) | Type::String) => scalars.is_empty(),
                (RecordAccess::ReadOnly, Type::Unit | Type::UInt(UInt::U32)) => {
                    scalars.is_empty() && self.terminal_projection(function)
                }
                (RecordAccess::ReadWrite, Type::UInt(UInt::U32) | Type::I32 | Type::F64) => {
                    self.word_update(function)
                }
                (RecordAccess::ReadWrite, Type::Unit) => {
                    scalars.iter().all(|ty| *ty == Type::UInt(UInt::U32))
                        || (scalars == [Type::Str] && self.text_replacement(function))
                        || (matches!(scalars, [Type::Bool | Type::I32 | Type::F64])
                            && self.word_update(function))
                        || (matches!(scalars,[Type::External(ExternalType::Record{record:r,access:RecordAccess::ReadOnly})] if r==record)
                            && self.field_copy(function))
                        || (matches!(scalars,[Type::External(ExternalType::Record{record:r,access:RecordAccess::ReadWrite})] if r==record)
                            && self.field_transfer(function))
                }
                (RecordAccess::ReadWrite, Type::Bool) if scalars == [Type::UInt(UInt::U32)] => {
                    forwards_indexed_update(function, functions, exports)
                        || self.word_update(function)
                }
                (RecordAccess::ReadWrite, Type::Bool) => matches!(
                    scalars,
                    [] | [Type::Bool]
                        | [Type::UInt(UInt::U32), Type::Str]
                        | [Type::UInt(UInt::U32), Type::UInt(UInt::U32), Type::Str]
                ),
                _ => false,
            };
            if !roots.insert(id.0)
                || !admitted
                || records.get(record.0).is_none()
                || !exports.iter().any(|export| export.function == id)
            {
                return Err(ExternalAbiError::InvalidRoot(id));
            }
        }

        let mut effects = BTreeSet::new();
        let mut event_guards = std::collections::BTreeMap::new();
        for entry in &self.capabilities {
            let wrong = ExternalAbiError::InvalidCapability(entry.id);
            let host = hosts.get(entry.id.0).ok_or_else(|| wrong.clone())?;
            if !effects.insert(entry.id.0) {
                return Err(wrong);
            }
            let field_type = |id: RecordId, field: usize| {
                records
                    .get(id.0)
                    .and_then(|record| record.fields.get(field))
                    .map(|field| field.ty)
            };
            let record = |record, access| Type::External(ExternalType::Record { record, access });
            let vector = |element, access| Type::External(ExternalType::Vector { element, access });
            let readonly = RecordAccess::ReadOnly;
            let writable = RecordAccess::ReadWrite;
            let observed_u32 = |record, field| {
                if !matches!(
                    field_type(record, field),
                    Some(Type::UInt(UInt::U32) | Type::Option(OptionPayload::UInt(UInt::U32)))
                ) {
                    return Err(wrong.clone());
                }
                Ok(Type::External(ExternalType::U32Observation {
                    record,
                    field,
                }))
            };
            let observed_optional = |record, field| {
                if field_type(record, field) != Some(Type::Option(OptionPayload::UInt(UInt::U32))) {
                    return Err(wrong.clone());
                }
                Ok(Type::External(ExternalType::OptionalU32Observation {
                    record,
                    field,
                }))
            };
            let data_observation =
                |record, field| Type::External(ExternalType::DataObservation { record, field });
            let detached_vector =
                |element| Type::External(ExternalType::DetachedVector { element });
            let data_matches = |actual, expected, detached| match (actual, expected) {
                (
                    Type::External(ExternalType::U32Observation { record, field }),
                    Type::UInt(UInt::U32),
                ) => observed_u32(record, field).is_ok(),
                (
                    Type::External(ExternalType::DataObservation { record, field }),
                    ty @ (Type::Bool | Type::String),
                ) => detached && field_type(record, field) == Some(ty),
                (actual, expected @ (Type::Bool | Type::UInt(UInt::U32) | Type::String)) => {
                    actual == expected
                }
                (actual, Type::Vector(VectorElement::Record(element))) => {
                    detached && actual == detached_vector(element)
                }
                _ => false,
            };
            let (parameters, result) = match entry.effect {
                ExternalEffect::RegisterEvent {
                    constructor,
                    target,
                    state,
                    event,
                    guard_event,
                    handle,
                } => {
                    let raw =
                        |id: RecordId| {
                            records.get(id.0).is_some_and(|r| matches!(
                        r.fields.as_slice(), [field] if field.ty == Type::UInt(UInt::U32)
                    ))
                        };
                    if event_guards
                        .insert(target.0, guard_event)
                        .is_some_and(|prior| prior != guard_event)
                        || !raw(event)
                        || !raw(handle)
                        || records.get(state.0).is_none()
                        || !exports.iter().any(|e| e.function == constructor)
                        || exports.iter().any(|e| e.function == target)
                        || functions.get(constructor.0).is_none_or(|f| {
                            !f.parameters.is_empty() || f.result != Type::Record(state)
                        })
                        || functions.get(target.0).is_none_or(|f| {
                            f.parameters != [record(state, writable), Type::Record(event)]
                                || f.result != Type::Unit
                        })
                    {
                        return Err(wrong);
                    }
                    // Only the selected constructor may register this target.
                    // Neither endpoint can be entered by an ordinary Core call.
                    let mut used = false;
                    for (index, function) in functions.iter().enumerate() {
                        for instruction in
                            function.blocks.iter().flat_map(|block| &block.instructions)
                        {
                            match instruction.operation {
                                Operation::HostCall { capability, .. }
                                    if capability == entry.id =>
                                {
                                    if index != constructor.0 {
                                        return Err(wrong);
                                    }
                                    used = true;
                                }
                                Operation::Call { function, .. }
                                    if function == target || function == constructor =>
                                {
                                    return Err(wrong);
                                }
                                _ => {}
                            }
                        }
                    }
                    if !used {
                        return Err(wrong);
                    }
                    (vec![], Type::Record(handle))
                }
                ExternalEffect::ObserveOwnedState { constructor, state } => {
                    // Registration checks authenticate the nullary constructor,
                    // its result layout and the matching private event targets.
                    if !self.capabilities.iter().any(|e|matches!(e.effect,
                        ExternalEffect::RegisterEvent{constructor:c,state:s,..} if c==constructor && s==state)) {
                        return Err(wrong);
                    }
                    let mut seen = false;
                    for (i, f) in functions.iter().enumerate() {
                        for step in f.blocks.iter().flat_map(|b| &b.instructions) {
                            if matches!(&step.operation,Operation::HostCall{capability,..} if *capability==entry.id)
                            {
                                if i != constructor.0 || seen {
                                    return Err(wrong);
                                }
                                seen = true;
                            }
                        }
                    }
                    if !seen {
                        return Err(wrong);
                    }
                    (vec![Type::Record(state)], record(state, readonly))
                }
                ExternalEffect::CaptureVector {
                    record: root,
                    field,
                    access,
                } => {
                    let Some(Type::Vector(VectorElement::Record(element))) =
                        field_type(root, field)
                    else {
                        return Err(wrong);
                    };
                    let parent_access = match host.parameters.as_slice() {
                        [
                            Type::External(ExternalType::Record {
                                record,
                                access: RecordAccess::ReadOnly,
                            }),
                        ] if *record == root && access == readonly => readonly,
                        _ => writable,
                    };
                    (vec![record(root, parent_access)], vector(element, access))
                }
                ExternalEffect::CaptureRecord {
                    record: parent,
                    field,
                    parent_access,
                    access,
                } => {
                    let Some(Type::Record(child)) = field_type(parent, field) else {
                        return Err(wrong);
                    };
                    if parent_access == readonly && access == writable {
                        return Err(wrong);
                    }
                    (vec![record(parent, parent_access)], record(child, access))
                }
                ExternalEffect::BorrowWireRecord { record: id } => {
                    // Only the guarded public argument can become a wire view.
                    // Captured children and handles passed to helpers are live
                    // observations and have no independent boundary check.
                    let receiver = record(id, readonly);
                    let mut used = false;
                    for (i, f) in functions.iter().enumerate() {
                        for (j, step) in f.blocks.iter().flat_map(|b| &b.instructions).enumerate() {
                            if let Operation::HostCall {
                                capability,
                                arguments,
                            } = &step.operation
                                && *capability == entry.id
                            {
                                if used
                                    || !roots.contains(&i)
                                    || j != 0
                                    || f.parameters != [receiver]
                                    || !matches!(f.blocks.as_slice(), [b] if matches!(
                                        b.parameters.as_slice(), [(arg, ty)] if *ty == receiver && arguments == &[*arg]
                                    ))
                                {
                                    return Err(wrong);
                                }
                                used = true;
                            }
                        }
                    }
                    if !used {
                        return Err(wrong);
                    }
                    (vec![receiver], Type::WireRecord(id))
                }
                ExternalEffect::ShareRecord { record: id } => {
                    (vec![record(id, writable)], record(id, readonly))
                }
                ExternalEffect::FinishU32 {
                    record: parent,
                    field,
                } => {
                    if field_type(parent, field) != Some(Type::UInt(UInt::U32)) {
                        return Err(wrong);
                    }
                    // This capability must occur only as the final read of one
                    // public projection, never as a conversion in another body.
                    let mut found = false;
                    for (index, function) in functions.iter().enumerate() {
                        for block in &function.blocks {
                            for step in &block.instructions {
                                if matches!(step.operation, Operation::HostCall{capability,..} if capability == entry.id)
                                {
                                    if found
                                        || !roots.contains(&index)
                                        || !self.terminal_projection(function)
                                        || !matches!(block.terminator,crate::Terminator::Return(id) if id == step.result)
                                    {
                                        return Err(wrong);
                                    }
                                    found = true;
                                }
                            }
                        }
                    }
                    if !found {
                        return Err(wrong);
                    }
                    (vec![record(parent, readonly)], Type::UInt(UInt::U32))
                }
                ExternalEffect::LoadWord {
                    record: parent,
                    field,
                }
                | ExternalEffect::LoadBool {
                    record: parent,
                    field,
                }
                | ExternalEffect::LoadNumeric {
                    record: parent,
                    field,
                }
                | ExternalEffect::StoreNumeric {
                    record: parent,
                    field,
                }
                | ExternalEffect::LoadTransferSource {
                    record: parent,
                    field,
                }
                | ExternalEffect::LoadCopySource {
                    record: parent,
                    field,
                } => {
                    let from_shared = matches!(entry.effect, ExternalEffect::LoadCopySource { .. });
                    let expected = if matches!(
                        entry.effect,
                        ExternalEffect::LoadNumeric { .. } | ExternalEffect::StoreNumeric { .. }
                    ) {
                        let Some(numeric @ (Type::I32 | Type::F64)) = field_type(parent, field)
                        else {
                            return Err(wrong);
                        };
                        numeric
                    } else if from_shared {
                        let Some(scalar @ (Type::UInt(UInt::U32) | Type::Bool)) =
                            field_type(parent, field)
                        else {
                            return Err(wrong);
                        };
                        scalar
                    } else if matches!(entry.effect, ExternalEffect::LoadBool { .. }) {
                        Type::Bool
                    } else {
                        Type::UInt(UInt::U32)
                    };
                    if field_type(parent, field) != Some(expected) {
                        return Err(wrong);
                    }
                    let mut found = false;
                    for (index, f) in functions.iter().enumerate() {
                        for step in f.blocks.iter().flat_map(|b| &b.instructions) {
                            if matches!(step.operation, Operation::HostCall{capability,..} if capability==entry.id)
                            {
                                let valid = if from_shared {
                                    self.field_copy(f)
                                } else if matches!(
                                    entry.effect,
                                    ExternalEffect::LoadTransferSource { .. }
                                ) {
                                    self.field_transfer(f)
                                } else {
                                    self.word_update(f)
                                };
                                if found || !roots.contains(&index) || !valid {
                                    return Err(wrong);
                                }
                                found = true;
                            }
                        }
                    }
                    if !found {
                        return Err(wrong);
                    }
                    if matches!(entry.effect, ExternalEffect::StoreNumeric { .. }) {
                        (vec![record(parent, writable), expected], Type::Unit)
                    } else {
                        (
                            vec![record(
                                parent,
                                if from_shared { readonly } else { writable },
                            )],
                            expected,
                        )
                    }
                }
                ExternalEffect::ReadU32Field {
                    record: parent,
                    field,
                    access,
                } => {
                    if field_type(parent, field) != Some(Type::UInt(UInt::U32)) {
                        return Err(wrong);
                    }
                    (vec![record(parent, access)], observed_u32(parent, field)?)
                }
                ExternalEffect::ReadDataField {
                    record: parent,
                    field,
                    access,
                } => {
                    if !matches!(
                        field_type(parent, field),
                        Some(Type::Bool | Type::String | Type::Enum(_))
                    ) {
                        return Err(wrong);
                    }
                    (
                        vec![record(parent, access)],
                        data_observation(parent, field),
                    )
                }
                ExternalEffect::TruthyBool { record, field } => {
                    if field_type(record, field) != Some(Type::Bool) {
                        return Err(wrong);
                    }
                    (vec![data_observation(record, field)], Type::Bool)
                }
                ExternalEffect::EqualsBool { record, field } => {
                    if field_type(record, field) != Some(Type::Bool) {
                        return Err(wrong);
                    }
                    (
                        vec![data_observation(record, field), Type::Bool],
                        Type::Bool,
                    )
                }
                ExternalEffect::MatchesEnum { record, field } => {
                    let Some(ty @ Type::Enum(_)) = field_type(record, field) else {
                        return Err(wrong);
                    };
                    (vec![data_observation(record, field), ty], Type::Bool)
                }
                ExternalEffect::ReadOptionalU32Field {
                    record: parent,
                    field,
                    access,
                } => (
                    vec![record(parent, access)],
                    observed_optional(parent, field)?,
                ),
                ExternalEffect::IsNullOptionalU32 {
                    record: parent,
                    field,
                } => (vec![observed_optional(parent, field)?], Type::Bool),
                ExternalEffect::ReadOptionalU32Payload {
                    record: parent,
                    field,
                } => (
                    vec![observed_optional(parent, field)?],
                    observed_u32(parent, field)?,
                ),
                ExternalEffect::EqualsU32 {
                    record: parent,
                    field,
                } => (
                    vec![observed_u32(parent, field)?, Type::UInt(UInt::U32)],
                    Type::Bool,
                ),
                ExternalEffect::CompareObservedU32 { .. } => {
                    let raw_word = |ty| match ty {
                        Type::External(ExternalType::U32Observation { record, field }) => {
                            observed_u32(record, field).is_ok()
                        }
                        _ => false,
                    };
                    let [left, right] = host.parameters.as_slice() else {
                        return Err(wrong);
                    };
                    let word = Type::UInt(UInt::U32);
                    if !(raw_word(*left) && (raw_word(*right) || *right == word)
                        || *left == word && raw_word(*right))
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Bool)
                }
                ExternalEffect::CheckedAddU32 {
                    record: parent,
                    field,
                } => {
                    let raw = observed_u32(parent, field)?;
                    (vec![raw, Type::UInt(UInt::U32)], raw)
                }
                ExternalEffect::WriteU32Field {
                    record: parent,
                    field,
                } => {
                    if field_type(parent, field) != Some(Type::UInt(UInt::U32)) {
                        return Err(wrong);
                    }
                    (
                        vec![record(parent, writable), observed_u32(parent, field)?],
                        Type::Unit,
                    )
                }
                ExternalEffect::WriteDataField {
                    record: parent,
                    field,
                } => {
                    let Some(
                        value @ (Type::UInt(UInt::U32)
                        | Type::Bool
                        | Type::String
                        | Type::Enum(_)
                        | Type::Option(OptionPayload::UInt(UInt::U32))),
                    ) = field_type(parent, field)
                    else {
                        return Err(wrong);
                    };
                    (vec![record(parent, writable), value], Type::Unit)
                }
                ExternalEffect::AppendRecord { element } => {
                    let layout = records.get(element.0).ok_or_else(|| wrong.clone())?;
                    let Some((receiver, fields)) = host.parameters.split_first() else {
                        return Err(wrong);
                    };
                    let detached = *receiver == detached_vector(element);
                    if (!detached && *receiver != vector(element, writable))
                        || fields.len() != layout.fields.len()
                        || !fields.iter().zip(&layout.fields).all(|(&actual, field)| {
                            !matches!(field.ty, Type::Vector(_))
                                && data_matches(actual, field.ty, detached)
                        })
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Unit)
                }
                ExternalEffect::EmptyDetachedVector { element } => {
                    let layout = records.get(element.0).ok_or_else(|| wrong.clone())?;
                    if !layout.fields.iter().all(|field| {
                        matches!(field.ty, Type::Bool | Type::UInt(UInt::U32) | Type::String)
                    }) {
                        return Err(wrong);
                    }
                    (vec![], detached_vector(element))
                }
                ExternalEffect::OwnDetachedRecord { record } => {
                    let layout = records.get(record.0).ok_or_else(|| wrong.clone())?;
                    let field_matches = |(&actual, field): (&Type, &crate::RecordField)| {
                        if let Type::Vector(VectorElement::Record(element)) = field.ty {
                            return actual == detached_vector(element)
                                && records.get(element.0).is_some_and(|row| {
                                    row.fields.iter().all(|f| {
                                        matches!(
                                            f.ty,
                                            Type::Bool | Type::UInt(UInt::U32) | Type::String
                                        )
                                    })
                                });
                        }
                        if let (
                            Type::External(ExternalType::DataObservation {
                                record,
                                field: source,
                            }),
                            Type::Enum(_),
                        ) = (actual, field.ty)
                        {
                            return field_type(record, source) == Some(field.ty);
                        }
                        data_matches(actual, field.ty, true)
                    };
                    if host.parameters.len() != layout.fields.len()
                        || !host
                            .parameters
                            .iter()
                            .zip(&layout.fields)
                            .all(field_matches)
                        || !host.parameters.iter().any(|ty| {
                            matches!(ty, Type::External(ExternalType::DetachedVector { .. }))
                        })
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Record(record))
                }
                ExternalEffect::CallDetachedRecord {
                    record,
                    checked_host,
                } => {
                    let layout = records.get(record.0).ok_or_else(|| wrong.clone())?;
                    let Some((Type::Str, fields)) = host.parameters.split_first() else {
                        return Err(wrong);
                    };
                    if fields.len() != layout.fields.len()
                        || !fields
                            .iter()
                            .zip(&layout.fields)
                            .all(|(&actual, field)| data_matches(actual, field.ty, true))
                        || hosts.get(checked_host.0).is_none_or(|checked| {
                            checked.parameters != [Type::Str, Type::Record(record)]
                                || checked.result != Type::Unit
                        })
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), Type::Unit)
                }
                ExternalEffect::LengthPositive { element } => {
                    (vec![vector(element, readonly)], Type::Bool)
                }
                ExternalEffect::IndexBelowLength { element } => (
                    vec![vector(element, readonly), Type::UInt(UInt::Usize)],
                    Type::Bool,
                ),
                ExternalEffect::IndexU32BelowLength { element } => (
                    vec![vector(element, readonly), Type::UInt(UInt::U32)],
                    Type::Bool,
                ),
                ExternalEffect::IndexRecord { element, access } => (
                    vec![vector(element, access), Type::UInt(UInt::Usize)],
                    record(element, access),
                ),
                ExternalEffect::IndexU32Record { element, access } => (
                    vec![vector(element, access), Type::UInt(UInt::U32)],
                    record(element, access),
                ),
                ExternalEffect::DetachedU32BelowLength { element } => (
                    vec![detached_vector(element), Type::UInt(UInt::U32)],
                    Type::Bool,
                ),
                ExternalEffect::DetachedU32Record { element } => (
                    vec![detached_vector(element), Type::UInt(UInt::U32)],
                    record(element, readonly),
                ),
                ExternalEffect::RemoveFirst { element } => {
                    (vec![vector(element, writable)], record(element, readonly))
                }
                ExternalEffect::RemoveU32At { element } => (
                    vec![vector(element, writable), Type::UInt(UInt::U32)],
                    record(element, readonly),
                ),
                ExternalEffect::CallObservedPrimitive { checked_host } => {
                    let checked = hosts.get(checked_host.0).ok_or_else(|| wrong.clone())?;
                    let primitive = |ty| {
                        matches!(
                            ty,
                            Type::Unit
                                | Type::Bool
                                | Type::UInt(UInt::U32)
                                | Type::Str
                                | Type::String
                        )
                    };
                    // Reuse the original checked operation's exact output, including
                    // the error nominal. No raw observation becomes a Core scalar.
                    let checked_unit = matches!(checked.result, Type::Result(layout)
                        if layout.payload(crate::ResultArm::Ok) == Type::Unit
                            && matches!(layout.payload(crate::ResultArm::Err),
                                Type::Record(error) if records.get(error.0).is_some_and(|record|
                                    matches!(record.fields.as_slice(), [field]
                                        if field.name == "name" && field.ty == Type::String))));
                    if !(primitive(checked.result) || checked_unit)
                        || checked.parameters.len() != host.parameters.len()
                        || !host
                            .parameters
                            .iter()
                            .any(|ty| matches!(ty, Type::External(_)))
                        || !host.parameters.iter().zip(&checked.parameters).all(
                            |(&actual, &expected)| {
                                if !primitive(expected) {
                                    return false;
                                }
                                match (actual, expected) {
                                    (
                                        Type::External(ExternalType::DataObservation {
                                            record,
                                            field,
                                        }),
                                        Type::Str | Type::String,
                                    ) => field_type(record, field) == Some(Type::String),
                                    (actual, expected) => {
                                        actual == expected || data_matches(actual, expected, true)
                                    }
                                }
                            },
                        )
                    {
                        return Err(wrong);
                    }
                    (host.parameters.clone(), checked.result)
                }
                ExternalEffect::CallU32Field {
                    record: row,
                    field,
                    checked_host,
                } => {
                    if field_type(row, field) != Some(Type::UInt(UInt::U32))
                        || hosts.get(checked_host.0).is_none_or(|checked| {
                            checked.parameters != [Type::UInt(UInt::U32)]
                                || checked.result != Type::Unit
                        })
                    {
                        return Err(wrong);
                    }
                    (vec![record(row, readonly)], Type::Unit)
                }
            };
            if host.parameters != parameters || host.result != result {
                return Err(wrong);
            }
        }
        Ok(())
    }
}
