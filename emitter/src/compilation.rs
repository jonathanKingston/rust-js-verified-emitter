//! Frontend selection and manifest admission; no JS generation or legacy shim.
use crate::{aeneas_core, llbc, llbc_unit};
use core_ir::{
    Boundary, CompilationUnit, Export, ExternalAbi, FunctionId, HostCapability, HostCapabilityId,
};
use serde::Deserialize;
use std::collections::BTreeSet;

pub mod aeneas_live;
mod mixed;
pub use mixed::emit_mixed;
pub mod named_callbacks;
pub mod payloads;
mod record_input;
pub use record_input::{RecordInput, record_root};
pub mod record_options;
mod returned_text;
mod string_arguments;
pub mod word_vectors;
pub use returned_text::compile_returned_text;
pub use string_arguments::results::compile_aeneas_text_results;
pub(crate) use string_arguments::results::{ErrorInput as TextResultError, Plan as TextResultPlan};
pub use string_arguments::{compile_string_arguments, results::compile_string_results};
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ExportSpec {
    name: String,
    function: usize,
}
#[derive(Deserialize)]
enum BoundarySpec {
    #[serde(rename = "checked_rust_scalars")]
    Scalars,
    #[serde(rename = "checked_rust_text")]
    Text,
    #[serde(rename = "checked_rust_options")]
    Options,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    roots: Vec<String>,
    exports: Vec<ExportSpec>,
    boundary: BoundarySpec,
    #[serde(default, deserialize_with = "source_artifacts")]
    source_artifacts: Option<aeneas_core::SourceArtifacts>,
    /// Records that stand for Rust payload enums, shown at the export
    /// boundary as `{ $tag: "Variant", field: value }` (the default emitter's
    /// wire shape). Variants are listed in declaration order with their field
    /// names (`_0`, `_1`, … for tuple variants); variant `V`'s field `i` is the
    /// record field named `V_i`.
    #[serde(default)]
    payload_views: Vec<PayloadViewSpec>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PayloadViewSpec {
    record: usize,
    variants: Vec<(String, Vec<String>)>,
}
fn payload_key(name: &str) -> bool {
    let mut chars = name.chars();
    name != "__proto__"
        && chars
            .next()
            .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
}
fn payload_views(
    program: &Program,
    specs: Vec<PayloadViewSpec>,
) -> Result<Vec<(core_ir::RecordId, core_ir::PayloadView)>, String> {
    specs
        .into_iter()
        .map(|spec| {
            let layout = program
                .records
                .get(spec.record)
                .ok_or("unknown payload view record")?;
            let mut variants = vec![];
            for (variant, keys) in spec.variants {
                if !payload_key(&variant) || variants.iter().any(|(v, _)| v == &variant) {
                    return Err("unsupported payload variant name".to_owned());
                }
                let mut fields: Vec<(String, usize)> = vec![];
                for (i, key) in keys.into_iter().enumerate() {
                    let slot_name = format!("{variant}_{i}");
                    let slot = layout
                        .fields
                        .iter()
                        .position(|f| f.name == slot_name)
                        .ok_or("payload view field has no record slot")?;
                    if !payload_key(&key) || fields.iter().any(|(k, _)| k == &key) {
                        return Err("unsupported payload field name".to_owned());
                    }
                    fields.push((key, slot));
                }
                variants.push((variant, fields));
            }
            Ok((
                core_ir::RecordId(spec.record),
                core_ir::PayloadView { variants },
            ))
        })
        .collect()
}
fn source_artifacts<'de, D>(
    deserializer: D,
) -> Result<Option<aeneas_core::SourceArtifacts>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    aeneas_core::SourceArtifacts::deserialize(deserializer).map(Some)
}
pub struct HostMapping {
    pub capability: HostCapabilityId,
    pub specifier: String,
    pub exported_name: String,
}

pub struct WireFieldMapping {
    pub capability: HostCapabilityId,
    pub field: usize,
}
#[derive(Default)]
pub struct HostTargets {
    pub imports: Vec<HostMapping>,
    pub owned_imports: Vec<HostMapping>,
    pub wire_imports: Vec<HostMapping>,
    pub wire_fields: Vec<WireFieldMapping>,
    pub external: Option<ExternalAbi>,
}
/// Raw frontend output. Close and validate it before target generation.
pub struct Program {
    pub functions: Vec<core_ir::Function>,
    pub records: Vec<core_ir::RecordLayout>,
    pub enums: Vec<core_ir::EnumLayout>,
}
/// Select a boundary before lowering. This never authorizes a body. The
/// ordinary LLBC decoder, nominal declaration and Core validators still
/// check the complete selected program, including all argument identities.
pub fn scalar_option_signature(source: &llbc::Source, decl: &llbc::Declaration) -> bool {
    let Ok(sig) = serde_json::from_value::<llbc::Signature>(decl.signature.clone()) else {
        return false;
    };
    sig.inputs.iter().chain([&sig.output]).any(|ty| {
        use llbc::{IntegerType, Scalar, Type};
        let Type::Adt(adt) = ty.get() else {
            return false;
        };
        let Some(Some(def)) = source.translated.type_decls.get(adt.id) else {
            return false;
        };
        let Ok(Some(payload)) = llbc::option_schema::payload(def, adt) else {
            return false;
        };
        match payload.get() {
            Type::Scalar(Scalar::Bool) => true,
            Type::Scalar(Scalar::Float(w)) => w == "F64",
            Type::Scalar(Scalar::Integer(IntegerType::Signed(w))) => w == "I32",
            other => other.unsigned("U32"),
        }
    })
}

pub fn compile(frontend: &str, input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if frontend != "llbc" && matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("checked Option inputs require LLBC".into());
    }
    let (program, profile) = match frontend {
        "aeneas" => aeneas_core::lower_with_profile(
            input,
            &manifest.roots,
            manifest.source_artifacts.as_ref(),
        )?,
        "llbc" => {
            let (source, profile) = checked_llbc(input, &manifest)?;
            let source = crate::llbc_specialization::prepare(source, input, &manifest.roots)?;
            (
                if matches!(manifest.boundary, BoundarySpec::Options) {
                    llbc_unit::lower_options(&source, &manifest.roots, profile, &[])?.0
                } else {
                    llbc_unit::lower_unit(&source, &manifest.roots, profile)?
                },
                profile,
            )
        }
        _ => return Err("unknown scalar frontend".into()),
    };
    if frontend == "aeneas" {
        return close_aeneas_results(program, profile, manifest);
    }
    close_program(program, profile, manifest, vec![], None)
}

/// A functional Aeneas export that returns a private `Result` is exported
/// through Core's canonical packer (`{ ok, err }` option slots), as the LLBC
/// payload path exports it.
fn close_aeneas_results(
    mut program: Program,
    profile: core_ir::PointerWidth,
    mut manifest: Manifest,
) -> Result<CompilationUnit, String> {
    if manifest
        .exports
        .iter()
        .any(|e| e.function >= manifest.roots.len())
    {
        return Err("export must refer to a selected root".into());
    }
    let mut packers: Vec<(core_ir::ResultType, FunctionId, core_ir::RecordId)> = vec![];
    let mut exports = vec![];
    for e in std::mem::take(&mut manifest.exports) {
        let root = FunctionId(e.function);
        let Some(function) = program.functions.get(e.function) else {
            return Err("export must refer to a selected root".into());
        };
        let core_ir::Type::Result(layout) = function.result else {
            exports.push(Export {
                name: e.name,
                function: root,
            });
            continue;
        };
        let parameters = function.parameters.clone();
        let (packer, record) = match packers.iter().find(|(l, _, _)| *l == layout) {
            Some(&(_, packer, record)) => (packer, record),
            None => {
                let record = core_ir::RecordId(program.records.len());
                program.records.push(core_ir::RecordLayout {
                    fields: core_ir::result_packing::fields(layout)?,
                });
                let packer = FunctionId(program.functions.len());
                program
                    .functions
                    .push(core_ir::result_packing::pack(layout, record)?);
                packers.push((layout, packer, record));
                (packer, record)
            }
        };
        let wrapper = FunctionId(program.functions.len());
        program.functions.push(core_ir::result_packing::wrapper(
            parameters, root, packer, record,
        ));
        exports.push(Export {
            name: e.name,
            function: wrapper,
        });
    }
    let boundary = match manifest.boundary {
        BoundarySpec::Scalars => Boundary::CheckedRustScalars,
        BoundarySpec::Text => Boundary::CheckedRustText,
        BoundarySpec::Options => Boundary::CheckedRustOptions,
    };
    let views = payload_views(&program, manifest.payload_views)?;
    let unit = validate_program(program, profile, boundary, exports, vec![], None)?;
    if views.is_empty() {
        Ok(unit)
    } else {
        unit.with_payload_views(views)
    }
}

pub(crate) use string_arguments::project_choice;

/// Pure scalar Option results. The String guard differs from the scalar Option ABI.
pub fn compile_option_values(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    let (text, boundary) = match manifest.boundary {
        BoundarySpec::Options => (false, Boundary::CheckedRustOptions),
        BoundarySpec::Text => (true, Boundary::CheckedRustStrings),
        BoundarySpec::Scalars => return Err("expected checked options or checked text".into()),
    };
    if manifest.source_artifacts.is_some()
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, export)| export.function != i)
    {
        return Err("expected ordered scalar Option roots".into());
    }
    let program = aeneas_core::lower_option_values(input, &manifest.roots, text)?;
    close_at_boundary(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
        boundary,
    )
}

/// Closed fixed-width signed casts, with source and byte proofs checked separately.
pub fn compile_signed_casts(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if manifest.source_artifacts.is_some()
        || !matches!(manifest.boundary, BoundarySpec::Scalars)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, export)| export.function != i)
    {
        return Err("signed casts require ordered roots with a checked scalar boundary".into());
    }
    let program = aeneas_core::lower_signed_casts(input, &manifest.roots)?;
    close_program(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        vec![],
        None,
    )
}

/// Functional text values with the original public string diagnostics.
/// Source correspondence is checked separately by the Lean certificates.
pub fn compile_text_values(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if manifest.source_artifacts.is_some() || !matches!(manifest.boundary, BoundarySpec::Text) {
        return Err("text values require a plain checked text boundary".into());
    }
    let program = aeneas_core::lower_text_values(input, &manifest.roots)?;
    let profile = aeneas_core::source_profile(input, None)?;
    close_at_boundary(
        program,
        profile,
        manifest,
        vec![],
        None,
        Boundary::CheckedRustStrings,
    )
}

/// Opt-in fresh vector results with fixed-width scalar or borrowed text inputs.
/// The caller must check the source and exact document certificate separately.
pub fn compile_fresh_aeneas(input: &[u8], manifest: &[u8]) -> Result<CompilationUnit, String> {
    let manifest = checked_manifest(manifest)?;
    if manifest.source_artifacts.is_some() || matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("fresh vectors require a plain checked scalar or text boundary".into());
    }
    if matches!(manifest.boundary, BoundarySpec::Text) {
        let functions = aeneas_core::text_copies(input, &manifest.roots)?
            .into_iter()
            .map(|(arity, copies)| {
                string_arguments::produce_text_vector(vec![core_ir::Type::Str; arity], &copies)
            })
            .collect();
        let profile = aeneas_core::source_profile(input, None)?;
        return close_at_boundary(
            Program {
                functions,
                records: vec![],
                enums: vec![],
            },
            profile,
            manifest,
            vec![],
            None,
            Boundary::CheckedRustStrings,
        );
    }
    let program = aeneas_core::lower_fresh_vectors(input, &manifest.roots)?;
    let profile = aeneas_core::source_profile(input, None)?;
    close_program(program, profile, manifest, vec![], None)
}

/// Link Aeneas's typed opaque calls using the pinned original source
/// declarations and the caller's generated host table.
pub fn compile_hosted_aeneas(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    if matches!(manifest.boundary, BoundarySpec::Options) {
        return Err("checked Option inputs require LLBC".into());
    }
    let artifacts = manifest
        .source_artifacts
        .as_ref()
        .ok_or("hosted Aeneas requires source_artifacts")?;
    let profile = aeneas_core::source_profile(input, Some(artifacts))?;
    let source: llbc::Source = serde_json::from_str(&artifacts.llbc)
        .map_err(|error| format!("Aeneas host source artifact: {error}"))?;
    let (program, capabilities, targets) =
        aeneas_core::lower_hosted_program(input, &manifest.roots, &source, authorized)?;
    Ok((
        close_program(program, profile, manifest, capabilities, None)?,
        targets,
    ))
}

/// Compile against the caller's authorized, generated host boundary table.
/// Target import identities accompany the validated Core unit as separate data.
/// For the reviewed static-text policy use a target checking returned Str
/// values, e.g. backend_js::lower_unit_with_checked_text_imports.
pub fn compile_hosted_llbc(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, Vec<HostMapping>), String> {
    let (unit, targets) = compile_hosted(input, manifest, authorized, HostedMode::Primitive)?;
    Ok((unit, targets.imports))
}

/// The caller authorizes the checked wire ABI for structural Option results.
/// This opt-in lane also accepts a checked owned-text scope whose selected
/// readonly calls resolve through the same authorized host table.
pub fn compile_hosted_llbc_wire(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(input, manifest, authorized, HostedMode::Wire)
}

/// Opt in to the witnessed live external root subset alongside checked host
/// and wire effects. Every public writable nominal source root needs a witness.
pub fn compile_hosted_llbc_external(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(input, manifest, authorized, HostedMode::External)
}

/// Standalone external roots cannot import capabilities. The unhosted
/// compiler selects this entry before lowering. No binding file opts in.
pub fn compile_standalone_external(
    input: &[u8],
    manifest: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    compile_hosted(
        input,
        manifest,
        br#"{"imports":{},"host_signatures":{}}"#,
        HostedMode::Standalone,
    )
}

enum HostedMode {
    Standalone,
    Primitive,
    Wire,
    External,
}

fn compile_hosted(
    input: &[u8],
    manifest: &[u8],
    authorized: &[u8],
    mode: HostedMode,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(manifest)?;
    let (source, profile) = checked_llbc(input, &manifest)?;
    let resolved = if matches!(mode, HostedMode::Primitive) {
        crate::llbc_host_capabilities::resolve_primitive(&source, authorized)?
    } else {
        crate::llbc_host_capabilities::resolve(&source, authorized)?
    };
    let (program, capabilities, targets) = if matches!(manifest.boundary, BoundarySpec::Options) {
        if !matches!(mode, HostedMode::Primitive) {
            return Err("checked Option inputs require primitive host authority".into());
        }
        llbc_unit::lower_options(&source, &manifest.roots, profile, &resolved)?
    } else if matches!(mode, HostedMode::External | HostedMode::Standalone) {
        if matches!(mode, HostedMode::Standalone)
            && (!resolved.is_empty()
                || source
                    .translated
                    .fun_decls
                    .iter()
                    .flatten()
                    .any(|d| d.item_meta.is_extern))
        {
            return Err("standalone updates require an unhosted source".into());
        }
        let exported = manifest.exports.iter().map(|e| e.function).collect();
        llbc_unit::lower_hosted_external(
            &source,
            &manifest.roots,
            profile,
            &resolved,
            &exported,
            authorized,
            matches!(mode, HostedMode::Standalone),
        )?
    } else {
        llbc_unit::lower_hosted(
            &source,
            &manifest.roots,
            profile,
            &resolved,
            matches!(mode, HostedMode::Wire),
        )?
    };
    let unit = close_program(
        program,
        profile,
        manifest,
        capabilities,
        targets.external.clone(),
    )?;
    Ok((unit, targets))
}

/// The returned product is a pure state witness. Only an independently
/// checked mutable Rust borrow can promote it to an external write.
pub fn compile_record_updates(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    record_updates(input, spec, false)
}

pub fn compile_pair_updates(
    input: &[u8],
    spec: &[u8],
) -> Result<(CompilationUnit, HostTargets), String> {
    record_updates(input, spec, true)
}

fn record_updates(
    input: &[u8],
    spec: &[u8],
    paired: bool,
) -> Result<(CompilationUnit, HostTargets), String> {
    let manifest = checked_manifest(spec)?;
    let text = matches!(manifest.boundary, BoundarySpec::Text);
    if matches!(manifest.boundary, BoundarySpec::Options)
        || manifest.exports.len() != manifest.roots.len()
        || manifest
            .exports
            .iter()
            .enumerate()
            .any(|(i, e)| e.function != i)
    {
        return Err("expected one scalar-boundary export per mutable product root".into());
    }
    let (program, capabilities, abi) = aeneas_core::record_updates::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
        text,
        paired,
    )?;
    let unit = close_at_boundary(
        program,
        core_ir::PointerWidth::Bits64,
        manifest,
        capabilities,
        Some(abi.clone()),
        if text {
            Boundary::CheckedRustStrings
        } else {
            Boundary::CheckedRustScalars
        },
    )?;
    Ok((
        unit,
        HostTargets {
            external: Some(abi),
            ..HostTargets::default()
        },
    ))
}

fn checked_manifest(bytes: &[u8]) -> Result<Manifest, String> {
    let manifest: Manifest =
        serde_json::from_slice(bytes).map_err(|e| format!("unit manifest: {e}"))?;
    let mut names = BTreeSet::new();
    if manifest
        .roots
        .iter()
        .any(|r| r.is_empty() || !names.insert(r))
    {
        return Err("duplicate/empty selected root".into());
    }
    Ok(manifest)
}

fn checked_llbc(
    input: &[u8],
    manifest: &Manifest,
) -> Result<(llbc::Source, core_ir::PointerWidth), String> {
    if matches!(manifest.boundary, BoundarySpec::Text) {
        return Err("borrowed text boundary requires Aeneas".into());
    }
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
    let profile = source.translated.pointer_width()?;
    Ok((source, profile))
}

fn close_program(
    program: Program,
    profile: core_ir::PointerWidth,
    manifest: Manifest,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
) -> Result<CompilationUnit, String> {
    let boundary = match manifest.boundary {
        BoundarySpec::Scalars => Boundary::CheckedRustScalars,
        BoundarySpec::Text => Boundary::CheckedRustText,
        BoundarySpec::Options => Boundary::CheckedRustOptions,
    };
    close_at_boundary(program, profile, manifest, capabilities, external, boundary)
}

fn close_at_boundary(
    program: Program,
    profile: core_ir::PointerWidth,
    manifest: Manifest,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
    boundary: Boundary,
) -> Result<CompilationUnit, String> {
    if manifest
        .exports
        .iter()
        .any(|e| e.function >= manifest.roots.len())
    {
        return Err("export must refer to a selected root".into());
    }
    let exports = manifest
        .exports
        .into_iter()
        .map(|e| Export {
            name: e.name,
            function: FunctionId(e.function),
        })
        .collect();
    let views = payload_views(&program, manifest.payload_views)?;
    let unit = validate_program(program, profile, boundary, exports, capabilities, external)?;
    if views.is_empty() {
        Ok(unit)
    } else {
        unit.with_payload_views(views)
    }
}

fn validate_program(
    program: Program,
    profile: core_ir::PointerWidth,
    boundary: Boundary,
    exports: Vec<Export>,
    capabilities: Vec<HostCapability>,
    external: Option<ExternalAbi>,
) -> Result<CompilationUnit, String> {
    if let Some(external) = external {
        CompilationUnit::validate_with_external_hosts(
            program.functions,
            exports,
            profile,
            program.records,
            program.enums,
            capabilities,
            external,
        )
    } else {
        CompilationUnit::validate_with_hosts(
            program.functions,
            exports,
            boundary,
            profile,
            program.records,
            program.enums,
            capabilities,
        )
    }
    .map_err(|e| e.to_string())
}
