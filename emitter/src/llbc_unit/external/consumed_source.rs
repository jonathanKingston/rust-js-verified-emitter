//! One owned record, one return assignment, then the original conditional
//! release. Project from the input itself, never from the guard's observations.
use super::Result;
use crate::llbc as l;
use crate::scalar_core::{
    RecordContext, dispatch_prefix::nominals, readonly_host_leaf, wire_drop::Releases,
};
use serde_json::{Value, json};
use std::collections::BTreeSet;

const BAD: &str = "consumption requires an exact record projection and generated release";

pub(in crate::llbc_unit) struct Consumed {
    pub(in crate::llbc_unit) input: l::Id,
    /// Nonempty, outside-in field path for a copied u32. None returns ().
    pub(in crate::llbc_unit) path: Option<Vec<usize>>,
}

fn projection(source: &l::Source, argument: &Value, use_value: &Value) -> Result<Vec<usize>> {
    let place = &use_value["Use"][0]["Copy"][0];
    let copy = readonly_host_leaf::copy_u32(source)?;
    let u32_type = json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}});
    if place["ty"] != u32_type || *use_value != json!({"Use":[{"Copy":[place,copy]},"Yes"]}) {
        return Err(BAD.into());
    }
    field_path(source, argument, place)
}

/// Authenticate the complete projection up to the given exact base place.
/// Read and write callers separately establish how they obtained that base.
pub(super) fn field_path(
    source: &l::Source,
    argument: &Value,
    place: &Value,
) -> Result<Vec<usize>> {
    let mut current = place;
    let mut path = vec![];
    while current != argument {
        let projection = &current["kind"]["Projection"];
        let parent = &projection[0];
        let field = projection[1]["Field"][1]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(BAD)?;
        let (_, fields) = nominals::product(source, &parent["ty"])?;
        let declared = fields.get(field).and_then(|f| f.get("ty")).ok_or(BAD)?;
        if *current != json!({"kind":{"Projection":[parent,{"Field":[null,field]}]},"ty":declared})
        {
            return Err(BAD.into());
        }
        path.push(field);
        current = parent;
    }
    if path.is_empty() {
        return Err(BAD.into());
    }
    path.reverse();
    Ok(path)
}

pub(in crate::llbc_unit) fn check(
    source: &l::Source,
    d: &l::Declaration,
    records: &RecordContext<'_>,
) -> Result<Consumed> {
    let body = &d.body["Structured"];
    let slots = body["locals"]["locals"].as_array().ok_or(BAD)?;
    let [ret, arg] = slots.as_slice() else {
        return Err(BAD.into());
    };
    let (input, output) = (&arg["ty"], &ret["ty"]);
    if !std::ptr::eq(d, nominals::function(source, d.def_id)?)
        || !nominals::closed_local(d)
        || !d.item_meta.attr_info.public
        || d.src != "Normal"
        || serde_json::to_value(&d.generics).ok() != Some(nominals::binders(false))
        || d.signature != nominals::signature(&[input], output)
        || d.body.as_object().is_none_or(|o| o.len() != 1)
        || body["locals"]["arg_count"] != 1
        || ret["index"] != 0
        || arg["index"] != 1
        || body["bound_body_regions"] != 1
    {
        return Err(BAD.into());
    }
    let (owner, _) = nominals::product(source, input)?;
    let adt: l::Adt = serde_json::from_value(input["Untagged"]["Adt"].clone()).map_err(|_| BAD)?;
    let steps = body["body"]["statements"].as_array().ok_or(BAD)?;
    let [start, assign, release, dead, exit] = steps.as_slice() else {
        return Err(BAD.into());
    };
    let drop = &release["kind"]["Drop"];
    let unwind = drop["on_unwind"]["statements"].as_array().ok_or(BAD)?;
    let [retire, resume] = unwind.as_slice() else {
        return Err(BAD.into());
    };
    let mut sites = BTreeSet::new();
    let place = json!({"kind":{"Local":1},"ty":input});
    let result = json!({"kind":{"Local":0},"ty":output});
    let rhs = &assign["kind"]["Assign"][1];
    if !steps
        .iter()
        .chain(unwind)
        .all(|s| s["id"].as_u64().is_some_and(|id| sites.insert(id)))
        || start["kind"] != json!({"StorageLive":0})
        || assign["kind"] != json!({"Assign":[result,rhs]})
        || release["kind"]
            != json!({"Drop":{"place":place,"fn_ptr":drop["fn_ptr"],
           "kind":"Conditional","on_unwind":drop["on_unwind"]}})
        || dead["kind"] != json!({"StorageDead":1})
        || exit["kind"] != "Return"
        || retire["kind"] != dead["kind"]
        || resume["kind"] != "UnwindResume"
        || body["body"]["id"].as_u64().is_none()
        || drop["on_unwind"]["id"].as_u64().is_none()
        || body["body"]["id"] == drop["on_unwind"]["id"]
    {
        return Err(BAD.into());
    }
    let releases = Releases::identify_records(source, records, &BTreeSet::from([owner.def_id]));
    if !releases.accepts(&adt, &drop["fn_ptr"], &drop["kind"], 1)? {
        return Err(BAD.into());
    }
    let path = if output == &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) {
        Some(projection(source, &place, rhs)?)
    } else {
        nominals::unit(source, output)?;
        if *rhs != json!({"Aggregate":[{"Adt":[output["Untagged"]["Adt"],null,null]},[]]}) {
            return Err(BAD.into());
        }
        None
    };
    Ok(Consumed {
        input: owner.def_id,
        path,
    })
}
