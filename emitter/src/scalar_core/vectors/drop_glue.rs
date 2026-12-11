//! Provenance and invocation checks for the no-op moved-vector drop case.
use super::{Intrinsics, Result, l, vector};
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn arguments(regions: Value, types: Value) -> Value {
    json!({"regions":regions,"types":types,"const_generics":[],"trait_refs":[]})
}

pub(super) fn global_allocator(source: &l::Source) -> Result<Option<l::Id>> {
    let mut candidates = source.translated.type_decls.iter().flatten().filter(|decl| {
        !decl.item_meta.is_local
            && !decl.item_meta.is_extern
            && decl.item_meta.lang_item.as_deref() == Some("GlobalAlloc")
            && matches!(decl.item_meta.name.as_slice(), [root, module, name]
                if root.ident()==Some("alloc") && module.ident()==Some("alloc") && name.ident()==Some("Global"))
            && decl.src == "Normal"
            && decl.kind == json!({"Struct":[]})
            && decl.generics.values().all(Vec::is_empty)
    });
    let id = candidates.next().map(|decl| decl.def_id);
    if candidates.next().is_some() {
        return Err("ambiguous Vec global allocator declaration".into());
    }
    Ok(id)
}

pub(super) fn identify(source: &l::Source, vector_id: l::Id) -> BTreeMap<l::Id, Result<()>> {
    let self_type = vector(vector_id, json!({"Untagged":{"TypeVar":{"Free":0}}}));
    source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|implementation| {
            implementation["src"] == "Builtin"
                && implementation["impl_trait"]["generics"]
                    == arguments(json!([]), json!([self_type]))
        })
        .filter_map(|implementation| {
            let id = implementation
                .pointer("/methods/0/skip_binder/id")
                .and_then(Value::as_u64)
                .and_then(|id| l::Id::try_from(id).ok())?;
            let checked =
                l::generated_destruct::check(source, implementation).and_then(|generated| {
                    if generated == id {
                        Ok(())
                    } else {
                        Err("moved Vec destructor identity mismatch".into())
                    }
                });
            Some((id, checked))
        })
        .fold(BTreeMap::new(), |mut declarations, (id, checked)| {
            declarations
                .entry(id)
                .and_modify(|result| *result = Err("ambiguous conditional Vec drop glue".into()))
                .or_insert(checked);
            declarations
        })
}

impl Intrinsics {
    pub(crate) fn validate_conditional_drop(
        &self,
        place: &l::Place,
        function: &Value,
        kind: &Value,
        on_unwind: &Value,
    ) -> Result<bool> {
        if !self.validate_drop_metadata(place, function, kind)? {
            return Ok(false);
        }
        super::super::moved_vectors::check_unwind(on_unwind)?;
        Ok(true)
    }
    pub(crate) fn validate_drop_metadata(
        &self,
        place: &l::Place,
        function: &Value,
        kind: &Value,
    ) -> Result<bool> {
        self.validate_instantiation(place, function, kind, "Conditional")
    }

    pub(crate) fn validate_precise_drop(
        &self,
        place: &l::Place,
        function: &Value,
        kind: &Value,
    ) -> Result<bool> {
        self.validate_instantiation(place, function, kind, "Precise")
    }

    fn validate_instantiation(
        &self,
        place: &l::Place,
        function: &Value,
        kind: &Value,
        expected_kind: &str,
    ) -> Result<bool> {
        let Some(element) = self.element_json(place.ty.get())? else {
            return Ok(false);
        };
        if kind != expected_kind {
            return Err(if expected_kind == "Conditional" {
                "only conditional Vec drops can be proved vacuous"
            } else {
                "wire Vec field requires a precise drop"
            }
            .into());
        }
        let id = function
            .pointer("/kind/Fun")
            .and_then(Value::as_u64)
            .and_then(|number| l::Id::try_from(number).ok())
            .ok_or("conditional Vec drop requires a resolved function")?;
        self.drop_glue
            .get(&id)
            .ok_or("unknown conditional Vec drop glue")?
            .clone()?;
        let allocator = self
            .global_allocator
            .ok_or("conditional Vec drop requires the global allocator")?;
        let allocator = json!({"Untagged":{"Adt":{"id":allocator,
            "generics":arguments(json!([]),json!([])),"builtin":null}}});
        let region = &function["generics"]["regions"];
        if !matches!(region.as_array().map(Vec::as_slice), Some([only])
            if only["Body"].as_u64().is_some() && only.as_object().is_some_and(|r| r.len()==1))
            || *function
                != json!({"kind":{"Fun":id},
                "generics":arguments(region.clone(),json!([element,allocator]))})
        {
            return Err("conditional Vec drop instantiation mismatch".into());
        }
        Ok(true)
    }
}
