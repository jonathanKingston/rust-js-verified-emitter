//! Nominal records for products. An enum owns one Option<Record> per
//! declaration-order variant, including a zero-field record for a unit arm.
//! Only a selected arm gets Some. No fictitious values for inactive fields.
use super::*;

fn label(v: &Value) -> Result<String> {
    let name = v["name"].as_str().ok_or("missing payload label")?;
    if name.is_empty()
        || name.starts_with(|c: char| c.is_ascii_digit())
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || v["attr_info"]["rename"] != Value::Null
    {
        return Err("unsupported payload label".into());
    }
    Ok(name.into())
}

impl Context<'_> {
    pub(super) fn ty(&mut self, t: &l::Type) -> Result<Ty> {
        if let l::Type::Adt(a) = t
            && let Some(ty) = self.special(a)?
        {
            return Ok(ty);
        }
        if let l::Type::Ref(_, inner, l::Mutability::Shared) = t {
            return Ok(Ty::Shared(self.value(inner.get(), 0)?));
        }
        self.value(t, 0).map(Ty::Owned)
    }

    pub(super) fn value(&mut self, t: &l::Type, depth: usize) -> Result<Type> {
        match t {
            l::Type::Adt(a) => self.adt(a, depth),
            l::Type::Scalar(l::Scalar::Bool) => Ok(Type::Bool),
            t if t.unsigned("U32") => Ok(WORD),
            t if self.signed_results && scalar_core::ty(t) == Ok(Type::I32) => Ok(Type::I32),
            t if self.products && matches!(scalar_core::ty(t), Ok(Type::I32 | Type::F64)) => {
                scalar_core::ty(t)
            }
            _ => Err("unsupported payload type".into()),
        }
    }

    pub(super) fn record(&mut self, fields: Vec<c::RecordField>) -> Result<c::RecordId> {
        if self.records.len() >= 512 || fields.len() > 64 {
            return Err("payload record budget".into());
        }
        let id = c::RecordId(self.records.len());
        self.records.push(c::RecordLayout { fields });
        Ok(id)
    }

    fn fields(&mut self, list: &[Value], depth: usize) -> Result<Vec<c::RecordField>> {
        let positional = list.first().is_some_and(|v| v["is_positional"] == true);
        list.iter()
            .enumerate()
            .map(|(i, v)| {
                let name = label(v)?;
                if v["is_positional"] != positional || (positional && name != format!("_{i}")) {
                    return Err("payload field order or positional label mismatch".into());
                }
                let ty: l::Untagged<l::Type> =
                    serde_json::from_value(v["ty"].clone()).map_err(|e| e.to_string())?;
                let ty = self.value(ty.get(), depth + 1)?;
                Ok(c::RecordField { name, ty })
            })
            .collect()
    }

    pub(super) fn adt(&mut self, a: &l::Adt, depth: usize) -> Result<Type> {
        if depth > 16 {
            return Err("recursive or deep payload type".into());
        }
        let source = self.source;
        let d = source
            .translated
            .type_decls
            .get(a.id)
            .and_then(Option::as_ref)
            .ok_or("unknown payload identity")?;
        let actual = serde_json::to_value(&a.generics).map_err(|e| e.to_string())?;
        if self.result.is_some_and(|r| r.def_id == a.id) {
            return Ok(Type::Result(self.result_type(a, depth)?));
        }
        if a.builtin.as_deref() == Some("Tuple") {
            let items = actual["types"]
                .as_array()
                .ok_or("invalid tuple arguments")?;
            if d.src != json!({"Builtin":"Tuple"}) || actual != args(json!(items)) {
                return Err("invalid payload tuple identity".into());
            }
            if items.is_empty() {
                return Ok(Type::Unit);
            }
            let mut fields = vec![];
            for (i, item) in items.iter().enumerate() {
                let ty: l::Untagged<l::Type> =
                    serde_json::from_value(item.clone()).map_err(|e| e.to_string())?;
                fields.push(c::RecordField {
                    name: format!("_{i}"),
                    ty: self.value(ty.get(), depth + 1)?,
                });
            }
            if let Some(id) = self
                .tuples
                .iter()
                .find(|id| self.records[id.0].fields == fields)
            {
                return Ok(Type::Record(*id));
            }
            let id = self.record(fields)?;
            self.tuples.push(id);
            return Ok(Type::Record(id));
        }
        if self.enums.select(a)? {
            local_name(self.source, &d.item_meta)?;
            if d.kind["Enum"]
                .as_array()
                .is_none_or(|variants| variants.iter().enumerate().any(|(i, v)| v["id"] != i))
            {
                return Err("noncanonical numeric variant identity".into());
            }
            return Ok(Type::Enum(
                self.enums.layout(a)?.ok_or("unselected numeric enum")?,
            ));
        }
        if a.builtin.is_some() || actual != args(json!([])) {
            return Err("payload type arguments or builtin mismatch".into());
        }
        if let Some(id) = self.nominal.get(&a.id) {
            return Ok(Type::Record(*id));
        }
        local_name(source, &d.item_meta)?;
        let layout = &d.layout[0]["value"];
        if d.src != "Normal"
            || d.ptr_metadata != "None"
            || serde_json::to_value(&d.generics).ok() != Some(empty_params())
            || d.kind.as_object().is_none_or(|o| o.len() != 1)
            || d.layout.as_array().is_none_or(|v| v.len() != 1)
            || d.layout[0]["key"] != source.translated.target_information[0].key
            || layout["repr"]
                != json!({"repr_algo":"Rust","align_modif":null,"transparent":false,"explicit_discr_type":null})
            || layout["inhabited"] != json!({"Untagged":"True"})
        {
            return Err("invalid local payload declaration or target".into());
        }
        let layouts = layout["variant_layouts"]
            .as_array()
            .ok_or("missing payload variant layouts")?;
        let check = |i: usize, fields: &[Value]| -> Result<()> {
            if layouts.get(i).is_none_or(|l| {
                l["field_offsets"]
                    .as_array()
                    .is_none_or(|a| a.len() != fields.len())
                    || l["inhabited"] != json!({"Untagged":"True"})
            }) {
                return Err("payload variant layout mismatch".into());
            }
            Ok(())
        };
        let id = if let Some(fields) = d.kind["Struct"].as_array() {
            if layouts.len() != 1 {
                return Err("invalid product layout".into());
            }
            check(0, fields)?;
            let fields = self.fields(fields, depth)?;
            self.record(fields)?
        } else {
            let variants = d.kind["Enum"]
                .as_array()
                .ok_or("expected local enum or struct")?;
            if variants.is_empty() || variants.len() > 32 || variants.len() != layouts.len() {
                return Err("invalid payload variant count".into());
            }
            let mut slots = vec![];
            for (i, v) in variants.iter().enumerate() {
                if v["id"] != i || v["discriminant"] != json!({"Signed":["Isize",i.to_string()]}) {
                    return Err("invalid payload variant identity or discriminant".into());
                }
                let fields = v["fields"].as_array().ok_or("missing payload fields")?;
                check(i, fields)?;
                let fields = self.fields(fields, depth)?;
                let payload = self.record(fields)?;
                slots.push(c::RecordField {
                    name: label(v)?,
                    ty: Type::Option(c::OptionPayload::Record(payload)),
                });
            }
            let id = self.record(slots)?;
            self.sums.insert(id, Sum::Tagged);
            id
        };
        self.nominal.insert(a.id, id);
        Ok(Type::Record(id))
    }
}
