//! Frontend selection and manifest admission; no JS generation or legacy shim.
use crate::{aeneas_core, llbc, llbc_unit};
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
    CheckedRustText,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    roots: Vec<String>,
    exports: Vec<ExportSpec>,
    boundary: BoundarySpec,
    #[serde(default, deserialize_with = "source_artifacts")]
    source_artifacts: Option<aeneas_core::SourceArtifacts>,
}
fn source_artifacts<'de, D>(
    deserializer: D,
) -> Result<Option<aeneas_core::SourceArtifacts>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    aeneas_core::SourceArtifacts::deserialize(deserializer).map(Some)
}
pub(crate) struct Program {
    pub functions: Vec<core_ir::Function>,
    pub records: Vec<core_ir::RecordLayout>,
    pub enums: Vec<core_ir::EnumLayout>,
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
    let (program, profile) = match frontend {
        "aeneas" => (
            aeneas_core::lower_program(input, &manifest.roots)?,
            aeneas_core::source_profile(input, manifest.source_artifacts.as_ref())?,
        ),
        "llbc" => {
            if manifest.source_artifacts.is_some() {
                return Err("LLBC does not accept Aeneas source_artifacts".into());
            }
            let source: llbc::Source =
                serde_json::from_slice(input).map_err(|e| format!("LLBC JSON: {e}"))?;
            if source.has_errors
                || source.charon_version != "0.1.336"
                || source.translated.preset != "Aeneas"
            {
                return Err("unexpected Charon format".into());
            }
            {
                let profile = source.translated.pointer_width()?;
                (
                    llbc_unit::lower_unit(&source, &manifest.roots, profile)?,
                    profile,
                )
            }
        }
        _ => return Err("unknown scalar frontend".into()),
    };
    let boundary = match manifest.boundary {
        BoundarySpec::CheckedRustScalars => Boundary::CheckedRustScalars,
        BoundarySpec::CheckedRustText if frontend == "aeneas" => Boundary::CheckedRustText,
        BoundarySpec::CheckedRustText => {
            return Err("borrowed text boundary requires Aeneas".into());
        }
    };
    if manifest
        .exports
        .iter()
        .any(|e| e.function >= manifest.roots.len())
    {
        return Err("export must refer to a selected root".into());
    }
    CompilationUnit::validate_with_layouts(
        program.functions,
        manifest
            .exports
            .into_iter()
            .map(|e| Export {
                name: e.name,
                function: FunctionId(e.function),
            })
            .collect(),
        boundary,
        profile,
        program.records,
        program.enums,
    )
    .map_err(|e| e.to_string())
}
