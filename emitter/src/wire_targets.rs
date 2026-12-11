//! The shared target policy for lazy checked host record and vector results.
use crate::compilation::{HostTargets, WireFieldMapping};
use crate::scalar_core::wire_field_type;
use core_ir as c;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn enroll(
    records: &[c::RecordLayout],
    roots: &[c::RecordId],
    capabilities: &mut Vec<c::HostCapability>,
    targets: &mut HostTargets,
) -> Result<BTreeMap<(c::RecordId, usize), c::HostCapabilityId>, String> {
    let mut elements = BTreeSet::new();
    for root in roots {
        let layout = records
            .get(root.0)
            .ok_or("missing checked wire root layout")?;
        for field in &layout.fields {
            if let c::Type::Vector(c::VectorElement::Record(element)) = field.ty
                && !roots.contains(&element)
            {
                elements.insert(element);
            }
        }
    }
    let mut fields = BTreeMap::new();
    for (record, vector_fields) in roots
        .iter()
        .copied()
        .map(|record| (record, true))
        .chain(elements.into_iter().map(|record| (record, false)))
    {
        let layout = records
            .get(record.0)
            .ok_or("missing checked wire element layout")?;
        for (field, layout) in layout.fields.iter().enumerate() {
            let Some(result) = wire_field_type(layout.ty) else {
                continue;
            };
            if !vector_fields && matches!(result, c::Type::WireVector(_)) {
                continue;
            }
            let capability = c::HostCapabilityId(capabilities.len());
            capabilities.push(c::HostCapability {
                name: format!("@wire/{}/{field}", record.0),
                parameters: vec![c::Type::WireRecord(record)],
                result,
            });
            if fields.insert((record, field), capability).is_some() {
                return Err("duplicate checked wire record layout".into());
            }
            targets
                .wire_fields
                .push(WireFieldMapping { capability, field });
        }
    }
    Ok(fields)
}
