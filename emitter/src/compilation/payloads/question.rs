//! Result::branch preserves both lanes. The Break payload is exactly
//! Result<!,E>, represented by E and usable only as a residual.
use super::*;

pub(super) fn control(source: &l::Source) -> Result<usize> {
    let mut candidates = source.translated.type_decls.iter().flatten().filter(|d| {
        d.item_meta.diagnostic_item == "ControlFlow"
            || conversion::path(
                &d.item_meta,
                &["core", "ops", "control_flow", "ControlFlow"],
            )
    });
    let d = candidates.next().ok_or("missing ControlFlow")?;
    let mut params = empty_params();
    params["types"] = json!([{"index":0,"name":"B","variance":"Covariant"},{"index":1,"name":"C","variance":"Covariant"}]);
    let m = &d.item_meta;
    if candidates.next().is_some()
        || m.is_local
        || m.is_extern
        || m.opacity != "Foreign"
        || !conversion::path(m, &["core", "ops", "control_flow", "ControlFlow"])
        || m.diagnostic_item != "ControlFlow"
        || m.lang_item.is_some()
        || d.src != "Normal"
        || d.ptr_metadata != "None"
        || serde_json::to_value(&d.generics).ok() != Some(params)
        || d.kind["Enum"].as_array().is_none_or(|v| v.len() != 2)
    {
        return Err("invalid standard ControlFlow".into());
    }
    for (i, name) in ["Continue", "Break"].into_iter().enumerate() {
        let v = &d.kind["Enum"][i];
        let field = &v["fields"][0];
        if v["name"] != name
            || v["id"] != i
            || v["discriminant"] != json!({"Signed":["Isize",i.to_string()]})
            || v["fields"].as_array().is_none_or(|v| v.len() != 1)
            || field["name"] != "_0"
            || field["is_positional"] != true
            || field["ty"] != json!({"Untagged":{"TypeVar":{"Free":1-i}}})
        {
            return Err("invalid ControlFlow variant or payload".into());
        }
    }
    Ok(d.def_id)
}

impl Context<'_> {
    pub(super) fn special(&mut self, a: &l::Adt) -> Result<Option<Ty>> {
        let Some(decl) = self.result else {
            return Ok(None);
        };
        let types = a
            .generics
            .get("types")
            .map(Vec::as_slice)
            .unwrap_or_default();
        if a.id == decl.def_id && types.first() == Some(&json!({"Untagged":"Never"})) {
            let [_, err] =
                l::result_schema::payloads(decl, a)?.ok_or("invalid residual arguments")?;
            return Ok(Some(Ty::Residual(self.value(err.get(), 1)?)));
        }
        if self
            .source
            .translated
            .type_decls
            .get(a.id)
            .and_then(Option::as_ref)
            .is_some_and(|d| d.item_meta.diagnostic_item == "ControlFlow")
        {
            let [residual, output] = types else {
                return Err("invalid ControlFlow arguments".into());
            };
            let err = &residual["Untagged"]["Adt"]["generics"]["types"][1];
            if a.id != control(self.source)?
                || a.builtin.is_some()
                || serde_json::to_value(&a.generics).ok() != Some(args(json!(types)))
                || *residual != conversion::adt(decl.def_id, json!([{"Untagged":"Never"},err]))
            {
                return Err("ControlFlow requires a Result residual".into());
            }
            let input = l::Adt {
                id: decl.def_id,
                builtin: None,
                generics: serde_json::from_value(args(json!([output, err])))
                    .map_err(|e| e.to_string())?,
            };
            return Ok(Some(Ty::Flow(self.result_type(&input, 0)?)));
        }
        Ok(None)
    }
}
