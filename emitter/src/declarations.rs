//! Declaration text for an admitted shared unit. Runtime JS remains Oxc built.
use core_ir::{CompilationUnit, Type, UInt};
use std::collections::BTreeSet;
pub fn emit(unit: &CompilationUnit) -> Result<String, String> {
    for export in unit.exports() {
        backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    }
    let mut used: BTreeSet<String> = unit.exports().iter().map(|e| e.name.clone()).collect();
    let aliases: Vec<_> = unit
        .records()
        .iter()
        .enumerate()
        .map(|(id, _)| {
            let mut name = format!("$Record{id}");
            while used.contains(&name) {
                name.push('$');
            }
            used.insert(name.clone());
            name
        })
        .collect();
    let ty = |ty| -> Result<String, String> {
        Ok(match ty {
            Type::UInt(UInt::U32) => "number".into(),
            Type::Bool => "boolean".into(),
            Type::Unit => "void".into(),
            Type::Record(id) => aliases
                .get(id.0)
                .ok_or("unknown record declaration")?
                .clone(),
            _ => return Err("unsupported declaration type".into()),
        })
    };
    let mut output = String::new();
    for (index, layout) in unit.records().iter().enumerate() {
        let fields = layout
            .fields
            .iter()
            .map(|f| {
                Ok(format!(
                    "{}: {}",
                    serde_json::to_string(&f.name).map_err(|e| e.to_string())?,
                    ty(f.ty)?
                ))
            })
            .collect::<Result<Vec<_>, String>>()?
            .join("; ");
        output.push_str(&format!("type {} = {{ {fields} }};\n", aliases[index]));
    }
    for export in unit.exports() {
        let function = unit.functions()[export.function.0].ir();
        let params = function
            .parameters
            .iter()
            .enumerate()
            .map(|(index, t)| {
                if !matches!(t, Type::UInt(UInt::U32) | Type::Bool) {
                    return Err("public declaration requires admitted scalar parameters".into());
                }
                Ok(format!("p{index}: {}", ty(*t)?))
            })
            .collect::<Result<Vec<_>, String>>()?
            .join(", ");
        output.push_str(&format!(
            "export function {}({params}): {};\n",
            export.name,
            ty(function.result)?
        ));
    }
    Ok(output)
}
