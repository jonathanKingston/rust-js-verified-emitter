//! Discover checked owned host handoffs in the original source scope.
use super::*;

type HostWitnesses<'a> = BTreeMap<l::Id, &'a ResolvedCapability>;

pub(crate) fn discover(
    source: &l::Source,
    caller: &l::Declaration,
    approved: &HostWitnesses<'_>,
    records: &RecordContext<'_>,
) -> Result<Vec<Witness>> {
    if approved.is_empty() {
        return Ok(vec![]);
    }
    let mut sites = Vec::new();
    collect_calls(&caller.body["Structured"]["body"], approved, &mut sites)?;
    sites
        .into_iter()
        .map(|(id, authority)| check(source, caller, id, authority, records))
        .collect()
}

fn collect_calls<'a>(
    block: &Value,
    approved: &HostWitnesses<'a>,
    sites: &mut Vec<(l::Id, &'a ResolvedCapability)>,
) -> Result<()> {
    let Some(statements) = block["statements"].as_array() else {
        return Ok(());
    };
    for statement in statements {
        let kind = &statement["kind"];
        if let Some(host) = kind["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
            .as_u64()
            .and_then(|id| l::Id::try_from(id).ok())
            .and_then(|id| approved.get(&id))
        {
            let id = statement["id"]
                .as_u64()
                .and_then(|id| l::Id::try_from(id).ok())
                .ok_or("fresh host record requires original call identity")?;
            sites.push((id, *host));
        }
        if let Some(branches) = kind["Switch"]["branches"].as_array() {
            for branch in branches {
                collect_calls(branch, approved, sites)?;
            }
        } else if let Some(body) = kind.get("Loop") {
            collect_calls(body, approved, sites)?;
        }
    }
    Ok(())
}
