//! Additional declaration evidence for a reviewed set of renamed imports.
//! The exact reviewed table and source crate must both agree.
use super::{Result, SchemaWitness, Schemas, l};
use serde_json::{Value, json};

const REVIEWED: &[&[u8]] = &[include_bytes!("../../../counter-host-bindings.json")];

pub(super) struct Authority {
    text: l::Id,
    unit: l::Id,
}

impl Authority {
    pub(super) fn select(source: &l::Source, bytes: &[u8], table: &Value) -> Result<Option<Self>> {
        let Some(name) = table.get("static_text_crate") else {
            return Ok(None);
        };
        // An exact byte comparison also excludes duplicate JSON members.
        if !REVIEWED.contains(&bytes) || name.as_str() != Some(&source.translated.crate_name) {
            return Err("unapproved static-text import table or source crate".into());
        }
        let builtin = |name: &str| {
            let mut matching = source
                .translated
                .type_decls
                .iter()
                .flatten()
                .filter(|d| d.src == json!({"Builtin":name}));
            let d = matching.next().ok_or("missing static-text builtin")?;
            if matching.next().is_some()
                || d.item_meta.is_local
                || d.item_meta.is_extern
                || d.generics.len() != 6
                || d.generics.values().any(|v| !v.is_empty())
                || source
                    .translated
                    .type_decls
                    .get(d.def_id)
                    .and_then(Option::as_ref)
                    .is_none_or(|x| x.def_id != d.def_id)
            {
                return Err("ambiguous static-text builtin identity");
            }
            Ok(d.def_id)
        };
        let authority = Self {
            text: builtin("Str")?,
            unit: builtin("Tuple")?,
        };
        let text = Self::builtin(authority.text, "Str");
        for d in source.translated.fun_decls.iter().flatten() {
            if d.item_meta.is_local
                && let Some(body) = d.body.get("Structured")
            {
                check_text_places(body, &text)?;
            }
        }
        Ok(Some(authority))
    }

    pub(super) fn declaration(
        &self,
        source: &l::Source,
        d: &l::Declaration,
        symbol: &str,
    ) -> Result<()> {
        let meta = &d.item_meta;
        if meta.opacity != "Opaque"
            || meta.attr_info.public
            || meta.lang_item.is_some()
            || !meta.diagnostic_item.is_null()
            || !matches!(meta.name.as_slice(), [l::PathPart::Ident {ident:(owner,x)}, l::PathPart::Ident{ident:(name,y)}]
                if owner == &source.translated.crate_name && name == symbol && x == 0 && y == 0)
            || source
                .translated
                .fun_decls
                .get(d.def_id)
                .and_then(Option::as_ref)
                .is_none_or(|x| x.def_id != d.def_id)
        {
            return Err("static-text host declaration identity mismatch".into());
        }
        Ok(())
    }

    fn builtin(id: l::Id, name: &str) -> Value {
        json!({"Untagged":{"Adt":{"id":id,"builtin":name,"generics":{
            "regions":[],"types":[],"const_generics":[],"trait_refs":[]}}}})
    }

    pub(super) fn parameter_contracts(
        &self,
        inputs: &[Value],
        parameters: &[SchemaWitness],
        regions: usize,
    ) -> Result<Vec<String>> {
        let mut next = 0;
        let mut contracts = vec![];
        for (raw, witness) in inputs.iter().zip(parameters) {
            if witness.borrowed {
                if witness.contract != "text"
                    || raw
                        != &json!({"Untagged":{"Ref":[{"Var":{"Free":next}},Self::builtin(self.text,"Str"),"Shared"]}})
                {
                    return Err("static-text parameter requires its own shared Str binder".into());
                }
                next += 1;
                contracts.push("&str".to_owned());
            } else {
                if raw != &json!({"Untagged":{"Scalar":{"Integer":{"Unsigned":"U32"}}}}) {
                    return Err("unsupported static-text scalar parameter".into());
                }
                contracts.push(witness.contract.clone());
            }
        }
        if next != regions {
            return Err("unused static-text host region".into());
        }
        Ok(contracts)
    }

    pub(super) fn result(
        &self,
        schemas: &Schemas<'_>,
        ty: &l::Type,
        raw: &Value,
    ) -> Result<SchemaWitness> {
        if let l::Type::Ref(_, inner, l::Mutability::Shared) = ty {
            if raw
                != &json!({"Untagged":{"Ref":["Static",Self::builtin(self.text,"Str"),"Shared"]}})
            {
                return Err("static text requires an immutable builtin &'static str result".into());
            }
            let mut witness = schemas.witness(inner.get(), &raw["Untagged"]["Ref"][1], 0, false)?;
            if witness.contract != "text" {
                return Err("expected a static Str host result".into());
            }
            witness.borrowed = true;
            witness.contract = "&'static str".into();
            return Ok(witness);
        }
        if raw != &Self::builtin(self.unit, "Tuple") {
            return Err("unsupported static-text host result".into());
        }
        schemas.witness(ty, raw, 0, false)
    }
}

// Str nominal identity and body regions are both erased in Core. Check the
// shared places (including metadata reads and call destinations) before that
// erasure. The usual typed LLBC lowering still checks control, operand use,
// literal byte lengths, reborrow bases, unwind paths and host instantiations.
fn check_text_places(body: &Value, text: &Value) -> Result<()> {
    let bound = body["bound_body_regions"]
        .as_u64()
        .ok_or("missing text body region bound")?;
    let locals = body["locals"]["locals"]
        .as_array()
        .ok_or("missing text local table")?;
    let mut pending = vec![body];
    while let Some(node) = pending.pop() {
        match node {
            Value::Array(values) => pending.extend(values),
            Value::Object(fields) => pending.extend(fields.values()),
            _ => continue,
        }
        let Some(ty) = node.get("ty") else { continue };
        if ty
            .pointer("/Untagged/Adt/builtin")
            .is_some_and(|name| name == "Str")
            && ty != text
        {
            return Err("static-text place has wrong builtin identity".into());
        }
        let Some(reference) = ty.pointer("/Untagged/Ref") else {
            continue;
        };
        if reference[1]["Untagged"]["Adt"]["builtin"] != "Str" {
            continue;
        }
        let region = reference[0]["Body"]
            .as_u64()
            .filter(|n| *n < bound)
            .ok_or("static-text place region out of scope")?;
        if ty != &json!({"Untagged":{"Ref":[{"Body":region},text,"Shared"]}}) {
            return Err("static-text place requires canonical shared Str".into());
        }
        if let Some(id) = node.pointer("/kind/Local") {
            let local = id
                .as_u64()
                .and_then(|n| usize::try_from(n).ok())
                .and_then(|i| locals.get(i));
            if local.is_none_or(|local| &local["index"] != id || &local["ty"] != ty) {
                return Err("static-text place disagrees with its local".into());
            }
        }
    }
    Ok(())
}
