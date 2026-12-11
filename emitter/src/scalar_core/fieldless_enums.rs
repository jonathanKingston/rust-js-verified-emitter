//! Checked LLBC admission for nominal Copy fieldless repr(u32) enums.
#![allow(dead_code)] // Shared-unit admission, not used by the legacy executable.
use super::{Result, c, l};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

type Tags = BTreeMap<l::Id, u32>;

#[derive(Default)]
pub(crate) struct Enums {
    schemas: BTreeMap<l::Id, Result<Tags>>,
    selected: BTreeMap<l::Id, c::EnumId>,
    pub layouts: Vec<c::EnumLayout>,
}

fn no_generics() -> Value {
    json!({"regions":[],"types":[],"const_generics":[],"trait_clauses":[],
        "outlives":[],"trait_type_constraints":[]})
}
fn type_args(types: Value) -> Value {
    json!({"regions":[],"types":types,"const_generics":[],"trait_refs":[]})
}
fn adt(id: l::Id) -> Value {
    json!({"Untagged":{"Adt":{"id":id,"generics":type_args(json!([])),"builtin":null}}})
}

impl Enums {
    pub(crate) fn identify(source: &l::Source) -> Self {
        let mut table = Self::default();
        for declaration in source.translated.type_decls.iter().flatten() {
            if declaration.kind.get("Enum").is_some()
                && declaration.layout.as_array().is_some_and(|entries| {
                    entries.iter().any(|entry| {
                        entry.pointer("/value/repr/explicit_discr_type/Unsigned")
                            == Some(&json!("U32"))
                    })
                })
            {
                table
                    .schemas
                    .insert(declaration.def_id, check(source, declaration));
            }
        }
        table
    }

    pub(crate) fn is_candidate(&self, adt: &l::Adt) -> bool {
        self.schemas.contains_key(&adt.id)
    }

    fn tags(&self, adt: &l::Adt) -> Result<Option<&Tags>> {
        let Some(result) = self.schemas.get(&adt.id) else {
            return Ok(None);
        };
        if adt.builtin.is_some()
            || serde_json::to_value(&adt.generics).ok() != Some(type_args(json!([])))
        {
            return Err("fieldless enum use has unsupported arguments".into());
        }
        match result {
            Ok(tags) => Ok(Some(tags)),
            Err(reason) => Err(reason.clone()),
        }
    }

    pub(crate) fn checked_copy_layout(&self, adt: &l::Adt) -> Result<bool> {
        self.tags(adt).map(|tags| tags.is_some())
    }

    pub(crate) fn select(&mut self, adt: &l::Adt) -> Result<bool> {
        let Some(tags) = self.tags(adt)? else {
            return Ok(false);
        };
        if !self.selected.contains_key(&adt.id) {
            let discriminants = tags.values().copied().collect();
            self.selected.insert(adt.id, c::EnumId(self.layouts.len()));
            self.layouts.push(c::EnumLayout { discriminants });
        }
        Ok(true)
    }

    pub(crate) fn layout(&self, adt: &l::Adt) -> Result<Option<c::EnumId>> {
        let Some(_) = self.tags(adt)? else {
            return Ok(None);
        };
        self.selected
            .get(&adt.id)
            .copied()
            .map(Some)
            .ok_or_else(|| "enum identity was not selected in the LLBC unit".into())
    }

    pub(crate) fn constructor_tag(&self, adt: &l::Adt, variant: l::Id) -> Result<u32> {
        self.tags(adt)?
            .and_then(|tags| tags.get(&variant))
            .copied()
            .ok_or_else(|| "unknown fieldless enum variant".into())
    }
}

fn check(source: &l::Source, declaration: &l::TypeDeclaration) -> Result<Tags> {
    let tags = l::u32_enum_variants(
        declaration,
        &l::Adt {
            id: declaration.def_id,
            builtin: None,
            generics: BTreeMap::new(),
        },
    )?;
    if tags.is_empty()
        || declaration.item_meta.is_extern
        || declaration.item_meta.opacity != "Transparent"
        || declaration.src != "Normal"
        || declaration.ptr_metadata != "None"
        || serde_json::to_value(&declaration.generics).ok() != Some(no_generics())
    {
        return Err("fieldless enum requires a local nongeneric inhabited declaration".into());
    }
    check_copy(source, declaration.def_id)?;
    let [target] = source.translated.target_information.as_slice() else {
        return Err("fieldless enum requires single target layout".into());
    };
    let [entry] = declaration
        .layout
        .as_array()
        .map(Vec::as_slice)
        .unwrap_or(&[])
    else {
        return Err("fieldless enum requires single target layout".into());
    };
    if entry["key"] != target.key {
        return Err("fieldless enum target layout mismatch".into());
    }
    let layout = &entry["value"];
    let four = json!({"Untagged":{"Constant":{"Untagged":{
        "kind":{"Integer":{"Unsigned":["Usize","4"]}},
        "ty":{"Untagged":{"Scalar":{"Integer":{"Unsigned":"Usize"}}}}
    }}}});
    let discriminator = &layout["discriminator"]["Branch"];
    let children = discriminator["children"]
        .as_array()
        .ok_or("missing enum discriminator cases")?;
    if layout["size"]["chosen"] != four
        || layout["align"]["chosen"] != four
        || layout["inhabited"] != json!({"Untagged":"True"})
        || !layout["union_chunks"].is_null()
        || discriminator["offset"]["chosen"] != 0
        || discriminator["int_ty"] != json!({"Unsigned":"U32"})
        || discriminator["fallback"] != "Invalid"
        || children.len() != tags.len()
    {
        return Err("fieldless enum layout is not a direct u32 tag".into());
    }
    let mut seen = BTreeSet::new();
    for arm in children {
        let id = arm[1]["Known"]
            .as_u64()
            .and_then(|raw| l::Id::try_from(raw).ok())
            .ok_or("malformed enum discriminator case")?;
        let tag = tags.get(&id).ok_or("unknown enum discriminator variant")?;
        let bound = json!({"Unsigned":["U32", tag.to_string()]});
        if !seen.insert(id) || *arm != json!([{"start":bound,"end":bound},{"Known":id}]) {
            return Err("fieldless enum discriminator does not match its declared tag".into());
        }
    }
    let variants = layout["variant_layouts"]
        .as_array()
        .ok_or("missing enum variant layouts")?;
    if variants.len() != tags.len()
        || variants.iter().zip(tags.values()).any(|(layout, tag)| {
            layout["field_offsets"] != json!([])
                || layout["inhabited"] != json!({"Untagged":"True"})
                || layout["tagger"] != json!([[0,{"Unsigned":["U32",tag.to_string()]}]])
        })
    {
        return Err("fieldless enum variant layout mismatch".into());
    }
    Ok(tags)
}

fn check_copy(source: &l::Source, id: l::Id) -> Result<()> {
    let mut traits = source.translated.trait_decls.iter().flatten().filter(|decl| {
        !decl.item_meta.is_local && !decl.item_meta.is_extern
            && decl.item_meta.lang_item.as_deref() == Some("Copy")
            && matches!(decl.item_meta.name.as_slice(), [package,module,name]
                if package.ident()==Some("core") && module.ident()==Some("marker") && name.ident()==Some("Copy"))
    });
    let kind = traits
        .next()
        .ok_or("fieldless enum requires the core Copy trait")?;
    if traits.next().is_some() {
        return Err("ambiguous core Copy trait".into());
    }
    let expected = json!({"id":kind.def_id,"generics":type_args(json!([adt(id)]))});
    let found = source
        .translated
        .trait_impls
        .iter()
        .flatten()
        .filter(|decl| {
            decl["impl_trait"] == expected
                && decl["item_meta"]["is_local"] == true
                && decl["item_meta"]["is_extern"] == false
                && decl["src"] == "Normal"
                && decl["is_negative"] == false
                && decl["is_unsafe"] == false
                && decl["generics"] == no_generics()
                && decl["methods"] == json!([])
        })
        .count();
    if found != 1 {
        return Err("fieldless enum requires one exact local Copy implementation".into());
    }
    Ok(())
}
