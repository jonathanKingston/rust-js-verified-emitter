//! Original-source witnesses for closed private editing flows. The caller
//! independently authenticates dependencies and authorizes external effects.
use super::*;
use crate::scalar_core::RecordContext;
use std::{collections::BTreeMap, ptr};

pub(crate) mod begin;

const SOURCE: &str = "editing requires its original closed call, branch and store schedule";
const CLEANUP: &str = "editing requires its original scope and unwind order";
const SELECTOR: &str = "editing promoted text differs from the authorized value";

struct Scope<'a> {
    body: &'a Value,
    slots: &'a [Value],
    unit: &'a Value,
    bound: u64,
    ids: BTreeMap<u64, usize>,
}

impl<'a> Scope<'a> {
    fn new(source: &l::Source, declaration: &'a l::Declaration, args: usize) -> Result<Self> {
        source.translated.pointer_width()?;
        if source.has_errors
            || source.translated.preset != "Aeneas"
            || source.charon_version != "0.1.336"
            || !matches!(
                serde_json::from_value::<l::Body>(declaration.body.clone()),
                Ok(l::Body::Structured(_))
            )
        {
            return Err(SOURCE.into());
        }
        let extracted = &declaration.body["Structured"];
        if extracted["locals"]["arg_count"] != args {
            return Err(SOURCE.into());
        }
        let slots = array(&extracted["locals"]["locals"])?;
        let unit = local_type(slots, 0)?;
        if !unit_type(unit) {
            return Err(SOURCE.into());
        }
        let body = &extracted["body"];
        let mut ids = BTreeMap::new();
        schedule::count_statement_ids(body, &mut ids);
        Ok(Self {
            body,
            slots,
            unit,
            bound: extracted["bound_body_regions"].as_u64().ok_or(SOURCE)?,
            ids,
        })
    }

    fn site(&self, row: &Value) -> Result<u64> {
        row["id"]
            .as_u64()
            .filter(|id| self.ids.get(id) == Some(&1))
            .ok_or(SOURCE.into())
    }

    fn temp(&self, place: &Value, ty: &Value) -> Result<l::Id> {
        if &place["ty"] != ty {
            return Err(SOURCE.into());
        }
        check_local(self.slots, place)
    }

    fn shared<'b>(&self, row: &'b Value, from: &Value, ty: &Value) -> Result<&'b Value> {
        let (destination, place, metadata) = borrow(row, "Shared")?;
        check_local(self.slots, destination)?;
        if place != from
            || reference(&destination["ty"], "Shared", self.bound)? != ty
            || *metadata != thin(self.unit)
        {
            return Err(SOURCE.into());
        }
        Ok(destination)
    }

    fn literal<'b>(
        &self,
        records: &RecordContext<'_>,
        original: &'b Value,
        forward: &'b Value,
        expected: &str,
    ) -> Result<(&'b Value, &'b Value, &'b Value)> {
        let (promoted, place, _) = borrow(original, "Shared")?;
        let (reborrow, borrowed, metadata) = borrow(forward, "Shared")?;
        let local = check_local(self.slots, promoted)?;
        check_local(self.slots, reborrow)?;
        let ty = reference(&promoted["ty"], "Shared", self.bound)?;
        let l::StatementKind::Assign(_, l::Rvalue::Ref(origin)) = typed_statement(original)?.kind
        else {
            return Err(SOURCE.into());
        };
        let l::StatementKind::Assign(_, l::Rvalue::Ref(copy)) = typed_statement(forward)?.kind
        else {
            return Err(SOURCE.into());
        };
        let width = tag(json!({"Scalar":{"Integer":{"Unsigned":"Usize"}}}));
        if !records.owned_text.canonical_str(parse_type(ty)?.get())
            || &place["ty"] != ty
            || reference(&reborrow["ty"], "Shared", self.bound)? != ty
            || *borrowed != dereference(local, &promoted["ty"], ty)
            || *metadata
                != json!({"Read":{"kind":{"Projection":[promoted,"PtrMetadata"]},"ty":width}})
            || !matches!(promoted_str::reborrow(&copy)?.kind, l::PlaceKind::Local(id) if id == local)
        {
            return Err(SOURCE.into());
        }
        if promoted_str::literal(&origin, records)? != expected {
            return Err(SELECTOR.into());
        }
        Ok((promoted, reborrow, ty))
    }

    fn call<'b>(
        &self,
        row: &'b Value,
        target: l::Id,
        regions: usize,
        args: &[Value],
        output: &Value,
        unwind_args: &[l::Id],
    ) -> Result<&'b Value> {
        let call = typed_call(row)?;
        let raw = &row["kind"]["Call"];
        let generics = &raw["call"]["func"]["Regular"]["generics"];
        if host_window::target(&call) != target
            || !host_window::call_arguments(&call, regions, self.bound)
            || array(&generics["regions"])?
                .iter()
                .filter_map(|region| region["Body"].as_u64())
                .collect::<BTreeSet<_>>()
                .len()
                != regions
            || raw["call"]["args"] != json!(args)
        {
            return Err(SOURCE.into());
        }
        let destination = &raw["dest"];
        self.temp(destination, output)?;
        endings(rows(&raw["on_unwind"])?, unwind_args, "UnwindResume")?;
        Ok(destination)
    }

    fn return_unit(&self, row: &Value) -> Result<()> {
        let result = json!({"Aggregate":[{"Adt":[self.unit["Untagged"]["Adt"],null,null]},[]]});
        if row["kind"] != json!({"Assign":[local_place(0,self.unit),result]}) {
            return Err(SOURCE.into());
        }
        Ok(())
    }

    fn distinct(&self, args: usize, places: &[&Value]) -> Result<()> {
        let mut seen = BTreeSet::new();
        for place in places {
            let id = check_local(self.slots, place)?;
            if id <= args || !seen.insert(id) {
                return Err(SOURCE.into());
            }
        }
        Ok(())
    }
}

fn closed(
    source: &l::Source,
    declaration: &l::Declaration,
    regions: usize,
    inputs: &[Value],
    output: &Value,
) -> Result<()> {
    let binder = parameters(json!((0..regions).map(|index| json!({
        "index":index,"name":null,"variance":"Covariant","mutability":"Unknown","late_bound":true
    })).collect::<Vec<_>>()));
    if !ptr::eq(declaration, declared(source, declaration.def_id)?)
        || declaration.src != "Normal"
        || !declaration.item_meta.is_local
        || declaration.item_meta.is_extern
        || declaration.item_meta.opacity != "Transparent"
        || declaration.body.get("Structured").is_none()
        || serde_json::to_value(&declaration.generics).ok() != Some(binder)
        || declaration.signature
            != json!({"abi":"Rust","is_unsafe":false,"is_variadic":false,
            "inputs":inputs,"output":output})
    {
        return Err(SOURCE.into());
    }
    Ok(())
}

fn formal(index: usize, referent: &Value, access: &str) -> Value {
    tag(json!({"Ref":[{"Var":{"Free":index}},referent,access]}))
}

fn optional_u32(source: &l::Source) -> Result<Value> {
    let id = l::option_schema::identify(source)?.ok_or(SOURCE)?;
    let payload = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
    Ok(tag(
        json!({"Adt":{"id":id,"builtin":null,"generics":arguments(json!([]),json!([payload]))}}),
    ))
}

fn array(value: &Value) -> Result<&[Value]> {
    value.as_array().map(Vec::as_slice).ok_or(SOURCE.into())
}

fn rows(value: &Value) -> Result<&[Value]> {
    array(&value["statements"])
}

fn moved(place: &Value) -> Value {
    json!({"Move":place})
}

fn boolean() -> Value {
    tag(json!({"Scalar":"Bool"}))
}

fn bool_constant(truth: bool) -> Value {
    tag(json!({"kind":{"Bool":truth},"ty":boolean()}))
}

fn bool_arms<'a>(row: &'a Value, condition: &Value) -> Result<(&'a Value, &'a Value)> {
    let switch = &row["kind"]["Switch"];
    let [yes, no] = array(&switch["branches"])? else {
        return Err(SOURCE.into());
    };
    if condition["ty"] != boolean()
        || switch["data"]
            != json!({
                "scrutinee":{"Value":moved(condition)},"branches":[[bool_constant(false),1]],"fallback":0
            })
    {
        return Err(SOURCE.into());
    }
    Ok((yes, no))
}

fn marker(row: &Value, operation: &str, local: l::Id) -> Result<()> {
    if row["kind"] != json!({operation:local}) {
        return Err(CLEANUP.into());
    }
    Ok(())
}

fn endings(tail: &[Value], ordered: &[l::Id], terminal: &str) -> Result<()> {
    let (last, preceding) = tail.split_last().ok_or(CLEANUP)?;
    if last["kind"] != terminal || preceding.len() != ordered.len() {
        return Err(CLEANUP.into());
    }
    for (row, local) in preceding.iter().zip(ordered) {
        marker(row, "StorageDead", *local)?;
    }
    Ok(())
}
