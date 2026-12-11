use core_ir as c;

fn scalar(ty: c::Type) -> bool {
    matches!(
        ty,
        c::Type::UInt(_) | c::Type::Str | c::Type::String | c::Type::Bool | c::Type::Unit
    )
}

fn owned(ty: c::Type, layouts: &[c::RecordLayout], active: &mut Vec<c::RecordId>) -> bool {
    match ty {
        c::Type::Vector(element) => owned(element.ty(), layouts, active),
        c::Type::Record(id) if !active.contains(&id) => {
            let Some(layout) = layouts.get(id.0) else {
                return false;
            };
            active.push(id);
            let valid = layout
                .fields
                .iter()
                .all(|field| owned(field.ty, layouts, active));
            active.pop();
            valid
        }
        c::Type::Enum(_) => true,
        other => scalar(other),
    }
}

/// Check the vector origins of the exact, typed private storage graph. The
/// reader and every projection can run arbitrary host observations. Their
/// types allow no owned vector import or reference to an owned destination.
/// In a successful run, copies, calls, and CFG edges transport values.
/// Empty and checked append are the only operations that grow the set of
/// owned vector values, even when a wire array reports an oversized length.
pub(crate) fn check_storage(
    bodies: &[c::Function],
    caps: &[c::HostCapability],
    records: &[c::RecordLayout],
    first: c::FunctionId,
    model: c::RecordId,
) -> Result<(), &'static str> {
    use c::Operation as Op;
    if !bodies
        .first()
        .is_some_and(|entry| entry.parameters.is_empty() && entry.result == c::Type::Record(model))
        || !owned(c::Type::Record(model), records, &mut vec![])
    {
        return Err("storage must return a closed owned Model");
    }
    for body in bodies {
        if !body
            .parameters
            .iter()
            .all(|&ty| scalar(ty) || matches!(ty, c::Type::WireRecord(_)))
        {
            return Err("storage helper would import owned model storage");
        }
        for instruction in body.blocks.iter().flat_map(|block| &block.instructions) {
            match &instruction.operation {
                Op::Call { function, .. }
                    if function
                        .0
                        .checked_sub(first.0)
                        .is_some_and(|id| id < bodies.len()) => {}
                Op::HostCall { capability, .. } => {
                    let cap = caps.get(capability.0).ok_or("unknown storage host")?;
                    if !cap
                        .parameters
                        .iter()
                        .all(|&ty| scalar(ty) || matches!(ty, c::Type::WireRecord(_)))
                        || !(scalar(cap.result)
                            || matches!(
                                cap.result,
                                c::Type::OptionalWireRecord(_) | c::Type::WireVector(_)
                            ))
                    {
                        return Err("storage host would carry owned model storage");
                    }
                }
                Op::Copy(_)
                | Op::Record { .. }
                | Op::RecordField { .. }
                | Op::RecordUpdate { .. }
                | Op::VectorEmpty(_)
                | Op::VectorAppendWithCapacityTrap { .. }
                | Op::WireVectorLength(_)
                | Op::WireVectorIndex { .. }
                | Op::Cast { .. }
                | Op::Binary { .. }
                | Op::Compare { .. }
                | Op::EnumConstruct { .. }
                | Op::StringAsStr(_)
                | Op::StringFromStr(_)
                | Op::StrTrim(_)
                | Op::StrIsEmpty(_) => {}
                Op::Literal(value) if scalar(value.ty()) => {}
                _ => return Err("storage introduces an unproved owned vector origin"),
            }
        }
    }
    Ok(())
}
