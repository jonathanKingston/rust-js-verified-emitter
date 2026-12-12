//! Guard a public shared receiver before the existing lazy wire traversal.
//! Preserve individual field reads, length observations and row identities.
use super::{Effects, RO, Result, call, host, l};
use crate::{llbc_unit::LoweredLlbc, scalar_core::RecordContext};
use core_ir as c;

pub(in crate::llbc_unit) fn candidate(
    d: &l::Declaration,
    signature: &l::Signature,
    records: &RecordContext<'_>,
    bindings: Option<&[u8]>,
) -> Result<Option<l::Id>> {
    let [input] = signature.inputs.as_slice() else {
        return Ok(None);
    };
    let l::Type::Ref(_, inner, l::Mutability::Shared) = input.get() else {
        return Ok(None);
    };
    let l::Type::Adt(adt) = inner.get() else {
        return Ok(None);
    };
    let l::Type::Adt(output) = signature.output.get() else {
        return Ok(None);
    };
    let writer = records.owned_text.is_string(signature.output.get());
    if adt.builtin.is_some() || output.builtin.is_some() {
        return Ok(None);
    }
    let l::Body::Structured(body) =
        serde_json::from_value(d.body.clone()).map_err(|e| format!("shared body: {e}"))?
    else {
        return Ok(None);
    };
    // Direct mapping loops have their own witnesses. A guarded traversal
    // enters through the existing typed wire and owner checks instead.
    if !writer
        && (body
            .body
            .statements
            .iter()
            .any(|s| matches!(s.kind, l::StatementKind::Loop(_)))
            || !body
                .body
                .statements
                .iter()
                .any(|s| matches!(s.kind, l::StatementKind::Switch(_))))
    {
        return Ok(None);
    }
    super::empty_policy(bindings)?;
    if !d.item_meta.attr_info.public
        || d.item_meta.opacity != "Transparent"
        || adt.generics.values().any(|v| !v.is_empty())
        || output.generics.values().any(|v| !v.is_empty())
    {
        return Err("guarded traversal requires a public closed declaration".into());
    }
    Ok(Some(adt.id))
}

pub(in crate::llbc_unit) fn wrap(unit: &mut LoweredLlbc<'_>, entry: c::FunctionId) -> Result<()> {
    let original = &unit.functions[entry.0];
    let [c::Type::WireRecord(record)] = original.parameters.as_slice() else {
        return Err("missing readonly wire argument".into());
    };
    let record = *record;
    let result = original.result;
    if !matches!(result, c::Type::Record(_) | c::Type::String)
        || !original
            .blocks
            .iter()
            .flat_map(|b| &b.instructions)
            .any(|i| matches!(i.operation, c::Operation::WireVectorIndex { .. }))
    {
        return Err("guarded traversal requires a checked wire index and owned result".into());
    }
    let receiver = c::Type::External(c::ExternalType::Record { record, access: RO });
    let mut effects = Effects {
        function: entry,
        capabilities: &mut unit.capabilities,
        abi: unit
            .targets
            .external
            .as_mut()
            .ok_or("missing shared input authority")?,
    };
    effects.abi.roots.push(entry);
    let borrow = effects.add(
        "borrow_wire",
        c::ExternalEffect::BorrowWireRecord { record },
        &[receiver],
        c::Type::WireRecord(record),
    );
    let inner = c::FunctionId(unit.functions.len());
    let wrapper = c::Function {
        parameters: vec![receiver],
        result,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), receiver)],
            instructions: vec![host(1, borrow, &[0]), call(2, inner, &[1])],
            terminator: c::Terminator::Return(c::ValueId(2)),
        }],
    };
    let body = std::mem::replace(&mut unit.functions[entry.0], wrapper);
    unit.functions.push(body);
    Ok(())
}

pub(in crate::llbc_unit) fn text_decoder(
    d: &l::Declaration,
    signature: &l::Signature,
    records: &RecordContext<'_>,
    bindings: Option<&[u8]>,
) -> Result<bool> {
    let [arg] = signature.inputs.as_slice() else {
        return Ok(false);
    };
    if !super::standalone::borrowed_text(records, arg.get()) {
        return Ok(false);
    }
    let l::Type::Adt(output) = signature.output.get() else {
        return Ok(false);
    };
    let Some(payload) = records.optional_payload(output)? else {
        return Ok(false);
    };
    if !matches!(payload.get(), l::Type::Adt(record) if record.builtin.is_none() && record.generics.values().all(Vec::is_empty))
    {
        return Ok(false);
    }
    super::empty_policy(bindings)?;
    if !d.item_meta.attr_info.public || d.item_meta.opacity != "Transparent" {
        return Err("borrowed decoder requires a public local declaration".into());
    }
    crate::scalar_core::text_calls::describe(d).ok_or("missing borrowed decoder signature")??;
    Ok(true)
}

/// The internal optional record has no public representation. Convert by
/// matching the original result once and using the existing owned Option ABI.
pub(in crate::llbc_unit) fn wrap_text(
    unit: &mut LoweredLlbc<'_>,
    entry: c::FunctionId,
) -> Result<()> {
    use super::{edge, instruction};
    let original = &unit.functions[entry.0];
    let ([c::Type::Str], c::Type::OptionalRecord(record)) =
        (original.parameters.as_slice(), original.result)
    else {
        return Err("borrowed decoder requires one text loan and a private optional record".into());
    };
    let payload = c::OptionPayload::Record(record);
    let inner = c::FunctionId(unit.functions.len());
    let v = c::ValueId;
    let wrapper = c::Function {
        parameters: vec![c::Type::Str],
        result: c::Type::Option(payload),
        blocks: vec![
            c::Block {
                parameters: vec![(v(0), c::Type::Str)],
                instructions: vec![call(1, inner, &[0])],
                terminator: c::Terminator::MatchOptionalRecord {
                    option: v(1),
                    some: edge(1, &[]),
                    none: edge(2, &[]),
                },
            },
            c::Block {
                parameters: vec![(v(2), c::Type::Record(record))],
                instructions: vec![instruction(3, c::Operation::OptionSome(v(2)))],
                terminator: c::Terminator::Return(v(3)),
            },
            c::Block {
                parameters: vec![],
                instructions: vec![instruction(4, c::Operation::OptionNone(payload))],
                terminator: c::Terminator::Return(v(4)),
            },
        ],
    };
    unit.targets
        .external
        .as_mut()
        .ok_or("missing borrowed text authority")?
        .roots
        .push(entry);
    let body = std::mem::replace(&mut unit.functions[entry.0], wrapper);
    unit.functions.push(body);
    Ok(())
}
