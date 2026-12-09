//! Frontend selection and manifest admission; no JS generation or legacy shim.
use crate::{aeneas_core, llbc, scalar_core};
use core_ir::{Boundary, CompilationUnit, Export, FunctionId};
use serde::Deserialize;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExportSpec {
    name: String,
    function: usize,
}
#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum BoundarySpec {
    CheckedRustScalars,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    roots: Vec<String>,
    exports: Vec<ExportSpec>,
    boundary: BoundarySpec,
}
pub fn compile(frontend: &str, input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest: Manifest =
        serde_json::from_slice(manifest).map_err(|e| format!("unit manifest: {e}"))?;
    let mut names = std::collections::BTreeSet::new();
    if manifest
        .roots
        .iter()
        .any(|r| r.is_empty() || !names.insert(r))
    {
        return Err("duplicate/empty selected root".into());
    }
    let functions = match frontend {
        "aeneas" => aeneas_core::lower(input, &manifest.roots)?,
        "llbc" => {
            let source: llbc::Source =
                serde_json::from_slice(input).map_err(|e| format!("LLBC JSON: {e}"))?;
            if source.charon_version != "0.1.336" || source.translated.preset != "Aeneas" {
                return Err("unexpected Charon format".into());
            }
            manifest
                .roots
                .iter()
                .map(|root| {
                    let declarations: Vec<_> = source
                        .translated
                        .fun_decls
                        .iter()
                        .flatten()
                        .filter(|d| {
                            d.item_meta.is_local
                                && !d.item_meta.is_extern
                                && d.src == "Normal"
                                && d.item_meta.name.last().and_then(llbc::PathPart::ident)
                                    == Some(root.as_str())
                        })
                        .collect();
                    if declarations.len() != 1 {
                        return Err("LLBC root must resolve uniquely".into());
                    }
                    scalar_core::lower(declarations[0])
                })
                .collect::<Result<Vec<_>, String>>()?
        }
        _ => return Err("unknown scalar frontend".into()),
    };
    let boundary = match manifest.boundary {
        BoundarySpec::CheckedRustScalars => Boundary::CheckedRustScalars,
    };
    CompilationUnit::new(
        functions,
        manifest
            .exports
            .into_iter()
            .map(|e| Export {
                name: e.name,
                function: FunctionId(e.function),
            })
            .collect(),
        boundary,
    )
    .map_err(|e| e.to_string())
}
