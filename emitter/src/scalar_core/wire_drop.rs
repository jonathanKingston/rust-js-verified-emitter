//! Admit only allocation-only drops of checked host wire record owners.
use super::{RecordContext, Result, l, wire_views};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(crate) struct Releases(BTreeMap<l::Id, Result<l::Id>>);

impl Releases {
    #[allow(dead_code)] // Only shared-unit discovery supplies host wire identities.
    pub(crate) fn identify(source: &l::Source, records: &RecordContext<'_>) -> Self {
        let check = Shapes { source, records };
        Self(
            records
                .wire_records
                .iter()
                .map(|&id| {
                    let ty = json!({"Untagged":{"Adt":{"id":id,"builtin":null,
                "generics":arguments(json!([]),json!([]))}}});
                    let glue = check
                        .product(id, &ty, &mut BTreeSet::new())
                        .map(|glue| glue.def_id);
                    (id, glue)
                })
                .collect(),
        )
    }

    pub(super) fn accepts(
        &self,
        adt: &l::Adt,
        pointer: &Value,
        kind: &Value,
        bound: u64,
    ) -> Result<bool> {
        let Some(glue) = self.0.get(&adt.id) else {
            return Ok(false);
        };
        let glue = *glue.as_ref().map_err(String::clone)?;
        check_pointer(pointer, kind, "Conditional", glue, json!([]), bound)?;
        Ok(true)
    }
}

fn arguments(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}

fn check_pointer(
    pointer: &Value,
    kind: &Value,
    expected_kind: &str,
    glue: l::Id,
    types: Value,
    bound: u64,
) -> Result<()> {
    let regions = &pointer["generics"]["regions"];
    if kind != expected_kind
        || !matches!(regions.as_array().map(Vec::as_slice), Some([region])
            if wire_views::body_region(region, bound))
        || *pointer != json!({"kind":{"Fun":glue},"generics":arguments(regions.clone(),types)})
    {
        return Err("wire release requires exact generated drop instantiation".into());
    }
    Ok(())
}

struct Shapes<'a, 'source> {
    source: &'source l::Source,
    records: &'a RecordContext<'source>,
}

impl<'source> Shapes<'_, 'source> {
    fn product(
        &self,
        id: l::Id,
        ty: &Value,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<&'source l::Declaration> {
        if visiting.len() == 32 || !visiting.insert(id) {
            return Err("wire release refuses recursive record drop shapes".into());
        }
        let result = self.check_product(id, ty, visiting);
        visiting.remove(&id);
        result
    }

    fn check_product(
        &self,
        id: l::Id,
        ty: &Value,
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<&'source l::Declaration> {
        let fields = self
            .source
            .translated
            .type_decls
            .iter()
            .flatten()
            .find(|decl| {
                decl.def_id == id
                    && decl.item_meta.is_local
                    && !decl.item_meta.is_extern
                    && decl.src == "Normal"
                    && decl.generics.values().all(Vec::is_empty)
            })
            .and_then(|decl| decl.kind["Struct"].as_array())
            .ok_or("wire release requires a closed local product")?;
        let glue_id = self.records.option_drops.product(id)?;
        let glue = self.function(glue_id)?;
        const SHAPE: &str = "unexpected generated wire drop body";
        let body = glue
            .body
            .as_object()
            .filter(|body| body.len() == 1)
            .and_then(|body| body.get("Structured"))
            .ok_or(SHAPE)?;
        let bound = body["bound_body_regions"]
            .as_u64()
            .ok_or("missing wire drop body regions")?;
        let unit = &glue.signature["output"];
        let mut owned = None;
        for (index, field) in fields.iter().enumerate() {
            let raw = &field["ty"];
            let field_ty: l::Untagged<l::Type> = serde_json::from_value(raw.clone())
                .map_err(|_| "invalid wire release field type")?;
            if !is_trivial(field_ty.get(), raw, unit) {
                if owned.is_some() {
                    return Err(SHAPE.into());
                }
                owned = Some((index, raw, field_ty));
            }
        }
        let locals = &body["locals"];
        let Some([ret, arg]) = locals["locals"].as_array().map(Vec::as_slice) else {
            return Err("unexpected generated wire drop locals".into());
        };
        let receiver = &arg["ty"];
        if locals["arg_count"] != 1
            || ret["index"] != 0
            || ret["ty"] != *unit
            || arg["index"] != 1
            || !matches!(receiver.pointer("/Untagged/Ref").and_then(Value::as_array).map(Vec::as_slice),
                Some([region, actual, mode])
                if wire_views::body_region(region, bound) && actual == ty && mode == "Mut")
        {
            return Err("unexpected generated wire drop receiver".into());
        }
        let statements = statement_kinds(&body["body"])?;
        let [live, field_drops @ .., assign, dead, ret] = statements.as_slice() else {
            return Err(SHAPE.into());
        };
        if **live != json!({"StorageLive":0})
            || **dead != json!({"StorageDead":1})
            || **ret != "Return"
        {
            return Err(SHAPE.into());
        }
        let field_drop = match (field_drops, owned) {
            ([], None) => None,
            ([drop], Some((index, raw, field_ty))) => Some((drop, index, raw, field_ty)),
            _ => return Err(SHAPE.into()),
        };
        if **assign
            != json!({"Assign":[{"kind":{"Local":0},"ty":unit},
            {"Aggregate":[{"Adt":[unit["Untagged"]["Adt"],null,null]},[]]}]})
        {
            return Err(SHAPE.into());
        }
        if let Some((statement, index, raw, field_ty)) = field_drop {
            let Some(drop) = statement
                .as_object()
                .filter(|obj| obj.len() == 1)
                .and_then(|obj| obj.get("Drop"))
                .filter(|drop| drop.as_object().is_some_and(|fields| fields.len() == 4))
            else {
                return Err(SHAPE.into());
            };
            let root = json!({"kind":{"Local":1},"ty":receiver});
            let base = json!({"kind":{"Projection":[root,"Deref"]},"ty":ty});
            if drop["place"]
                != json!({"kind":{"Projection":[base,{"Field":[null,index]}]},"ty":raw})
                || statement_kinds(&drop["on_unwind"])?
                    != [&json!({"StorageDead":1}), &json!("UnwindResume")]
            {
                return Err(SHAPE.into());
            }
            self.field_drop(field_ty.get(), raw, drop, (unit, bound), visiting)?;
        }
        Ok(glue)
    }

    fn field_drop(
        &self,
        ty: &l::Type,
        raw: &Value,
        drop: &Value,
        (unit, bound): (&Value, u64),
        visiting: &mut BTreeSet<l::Id>,
    ) -> Result<()> {
        let pointer = &drop["fn_ptr"];
        let kind = &drop["kind"];
        if let Some(element) = self.records.vectors.element(ty)? {
            let raw_element = &raw["Untagged"]["Adt"]["generics"]["types"][0];
            if !is_trivial(element.get(), raw_element, unit) {
                let l::Type::Adt(adt) = element.get() else {
                    return Err("wire release refuses the Vec element drop shape".into());
                };
                self.product(adt.id, raw_element, visiting)?;
            }
            let place = serde_json::from_value(drop["place"].clone())
                .map_err(|_| "invalid wire Vec drop place")?;
            if !self
                .records
                .vectors
                .validate_precise_drop(&place, pointer, kind)?
            {
                return Err("wire release requires standard Vec drop metadata".into());
            }
            let regions = &pointer["generics"]["regions"];
            let glue = pointer["kind"]["Fun"]
                .as_u64()
                .and_then(|id| l::Id::try_from(id).ok())
                .ok_or("missing wire Vec drop function")?;
            if !wire_views::body_region(&regions[0], bound) || self.function(glue)?.body != "Opaque"
            {
                return Err("wire release requires opaque standard Vec drop glue".into());
            }
            return Ok(());
        }
        let l::Type::Adt(adt) = ty else {
            return Err("wire release refuses the field drop shape".into());
        };
        let glue = if self.records.owned_text.is_string(ty) {
            let mut entries = self
                .source
                .translated
                .trait_impls
                .iter()
                .flatten()
                .filter(|entry| {
                    entry["src"] == "Builtin"
                        && entry["impl_trait"]["generics"]["types"] == json!([raw])
                });
            let entry = entries.next().ok_or("missing standard String drop glue")?;
            if entries.next().is_some() {
                return Err("ambiguous standard String drop glue".into());
            }
            let id = l::generated_destruct::check(self.source, entry)?;
            if self.function(id)?.body != "Opaque" {
                return Err("wire release requires opaque standard String drop glue".into());
            }
            id
        } else {
            self.product(adt.id, raw, visiting)?.def_id
        };
        check_pointer(pointer, kind, "Precise", glue, json!([]), bound)
    }

    fn function(&self, id: l::Id) -> Result<&'source l::Declaration> {
        self.source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.def_id == id)
            .ok_or_else(|| "missing checked wire drop function".into())
    }
}

fn statement_kinds(block: &Value) -> Result<Vec<&Value>> {
    block["statements"]
        .as_array()
        .ok_or("missing generated wire drop statements")?
        .iter()
        .map(|statement| {
            statement
                .get("kind")
                .ok_or_else(|| "missing wire drop statement kind".into())
        })
        .collect()
}

fn is_trivial(ty: &l::Type, raw: &Value, unit: &Value) -> bool {
    raw == unit
        || matches!(
            super::ty(ty),
            Ok(core_ir::Type::Bool | core_ir::Type::UInt(_))
        )
}
