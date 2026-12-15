//! Partition a heterogeneous unhosted selection before lowering. Every group
//! is checked against the original LLBC, including all its reachable callees.
//! No failed matcher is retried under another boundary.
use super::{
    BoundarySpec, Manifest, checked_llbc, checked_manifest, compile, compile_string_arguments,
    payloads, record_options, word_vectors,
};
use crate::{
    declarations, llbc as l,
    scalar_core::{owned_text, promoted_str, vectors},
};
use core_ir::{Type, UInt, VectorElement};
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
const INVALID: &str = "invalid mixed public selection";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Family {
    Scalars,
    Vectors,
    Text,
    TextResults,
    Results,
    RecordOptions,
    Payloads,
    Products,
    External,
}

fn optional_record(source: &l::Source, ty: &l::Type) -> bool {
    let l::Type::Adt(a) = ty else { return false };
    let types = &source.translated.type_decls;
    let Some(Some(d)) = types.get(a.id) else {
        return false;
    };
    let Ok(Some(payload)) = l::option_schema::payload(d, a) else {
        return false;
    };
    matches!(payload.get(), l::Type::Adt(row) if types.get(row.id).and_then(Option::as_ref)
        .is_some_and(|item|item.item_meta.is_local && item.kind["Struct"].is_array()))
}

struct Plan {
    groups: BTreeMap<Family, Vec<usize>>,
    options: bool,
    returns_record: bool,
}

// These hints never authorize a declaration or body. They reproduce the
// existing receiver-first selection independently for each selected root.
fn partition(source: &l::Source, manifest: &Manifest) -> Result<Plan> {
    let vectors = vectors::Intrinsics::type_metadata(source)?;
    let text = owned_text::Intrinsics::identify(source)?;
    let result = l::result_schema::identify(source)?;
    let option = l::option_schema::identify(source)?;
    let mut groups = BTreeMap::<Family, Vec<usize>>::new();
    let mut options = false;
    let mut returns_record = false;
    for (index, name) in manifest.roots.iter().enumerate() {
        let mut roots = source.translated.fun_decls.iter().flatten().filter(|d| {
            d.item_meta.is_local
                && d.src == "Normal"
                && d.item_meta.attr_info.public
                && d.item_meta.name.last().and_then(l::PathPart::ident) == Some(name)
        });
        let d = roots.next().ok_or(INVALID)?;
        if roots.next().is_some() {
            return Err(INVALID.into());
        }
        let sig: l::Signature = serde_json::from_value(d.signature.clone()).map_err(|_| INVALID)?;
        returns_record |= super::record_input::is_local_record(source, sig.output.get());
        // The live record receiver determines storage and loans even
        // when a later argument also looks like an independent text root.
        let kind = if let Some(role) = super::record_root(source, d) {
            match role {
                super::RecordInput::External => Family::External,
                super::RecordInput::Product => Family::Products,
            }
        } else if vectors.word_element(d).is_some()
            || vectors.nested_element(d).is_some()
            || vectors.row_candidate(source, d)
            || vectors.vector_field(source, d).is_some()
            || vectors.optional_element(d, option).is_some()
        {
            Family::Vectors
        } else if sig
            .inputs
            .iter()
            .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
            || super::string_arguments::text_vector_root(&sig, &vectors, &text)
        {
            if result.is_some_and(|r| matches!(sig.output.get(),l::Type::Adt(a) if a.id==r.def_id))
                && sig
                    .inputs
                    .iter()
                    .any(|v| promoted_str::shared_ref(v.get()) || text.is_string(v.get()))
            {
                Family::TextResults
            } else {
                Family::Text
            }
        } else if result.is_some_and(|r| {
            sig.inputs
                .iter()
                .any(|v| matches!(v.get(),l::Type::Adt(adt) if adt.id==r.def_id))
        }) {
            Family::Results
        } else if sig
            .inputs
            .iter()
            .chain([&sig.output])
            .any(|v| optional_record(source, v.get()))
        {
            Family::RecordOptions
        } else if result
            .is_some_and(|r| matches!(sig.output.get(),l::Type::Adt(a) if a.id==r.def_id))
        {
            Family::Payloads
        } else {
            // An outer external selection can include a primitive Option
            // root. Its own manifest must authorize the Option boundary.
            options |= super::scalar_option_signature(source, d);
            Family::Scalars
        };
        groups.entry(kind).or_default().push(index);
    }
    Ok(Plan {
        groups,
        options,
        returns_record,
    })
}

// Root numbers in the original manifest point into the whole selection.
// Each submanifest is dense, with the same spelling and binding for each root.
fn spec(manifest: &Manifest, indices: &[usize], options: bool) -> Vec<u8> {
    let roots = indices
        .iter()
        .map(|&i| &manifest.roots[i])
        .collect::<Vec<_>>();
    let exports = indices
        .iter()
        .enumerate()
        .map(|(function, &i)| json!({"name":manifest.exports[i].name,"function":function}))
        .collect::<Vec<_>>();
    let boundary = if options {
        "checked_rust_options"
    } else {
        "checked_rust_scalars"
    };
    json!({"roots":roots,"exports":exports,"boundary":boundary})
        .to_string()
        .into_bytes()
}

fn scalar(ty: Type, options: bool) -> bool {
    matches!(
        ty,
        Type::Bool | Type::UInt(UInt::U32) | Type::F64 | Type::I32
    ) || (options
        && matches!(
            ty,
            Type::Option(
                core_ir::OptionPayload::UInt(UInt::U32)
                    | core_ir::OptionPayload::Bool
                    | core_ir::OptionPayload::I32
                    | core_ir::OptionPayload::F64
            )
        ))
}

fn scalar_section(unit: &core_ir::CompilationUnit) -> Result<()> {
    // An owned, fresh word vector can be returned by a scalar constructor.
    // No vector input, borrowed identity or record alias crosses this path.
    let options = unit.boundary() == core_ir::Boundary::CheckedRustOptions;
    if !unit.records().is_empty()
        || unit.exports().iter().any(|e| {
            let ir = unit.functions()[e.function.0].ir();
            !ir.parameters.iter().copied().all(|t| scalar(t, options))
                || !(scalar(ir.result, options)
                    || ir.result == Type::Unit
                    || (!options
                        && matches!(ir.result, Type::Vector(VectorElement::UInt(UInt::U32)))))
        })
    {
        return Err("unsupported mixed scalar signature".into());
    }
    Ok(())
}

pub fn emit_mixed(input: &[u8], selection: &[u8]) -> Result<Option<(String, String)>> {
    let manifest = checked_manifest(selection)?;
    if manifest.roots.len() < 2 || matches!(manifest.boundary, BoundarySpec::Text) {
        return Ok(None);
    }
    let (source, width) = checked_llbc(input, &manifest)?;
    let Plan {
        groups,
        options,
        returns_record,
    } = partition(&source, &manifest)?;
    // Record constructors and projections share a nominal record table
    // with the live receivers and codecs in an external unit. Keep the
    // complete selection under that validator, including text decoders.
    if returns_record && groups.contains_key(&Family::External) {
        return Ok(None);
    }
    if groups.len() < 2 {
        return Ok(None);
    }
    // Keep established product/scalar, external/scalar and payload/scalar
    // programs in a single closed unit when the boundaries are compatible.
    if !options
        && groups.len() == 2
        && groups.contains_key(&Family::Scalars)
        && [Family::Products, Family::External, Family::Payloads]
            .iter()
            .any(|k| groups.contains_key(k))
    {
        return Ok(None);
    }
    let mut names = BTreeSet::new();
    if source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .any(|d| d.item_meta.is_extern)
        || manifest.roots.len() != manifest.exports.len()
        || manifest.exports.iter().enumerate().any(|(i, e)| {
            e.function != i
                || !backend_js::is_binding_name(&e.name)
                || e.name.starts_with('$')
                || !names.insert(&e.name)
        })
    {
        return Err(INVALID.into());
    }
    let mut module = backend_js::ClosedModule::new(width);
    let mut types = String::new();
    for (family, indices) in groups {
        let selected = spec(&manifest, &indices, family == Family::Scalars && options);
        module = match family {
            Family::Vectors => {
                let roots = word_vectors::compile(input, &selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations()?);
                module.with_vectors(&roots.0)
            }
            Family::TextResults => {
                let roots = super::compile_string_results(input, &selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations());
                module.with_text_results(&roots.0)
            }
            Family::Text => {
                let unit = compile_string_arguments(input, &selected)?.ok_or(INVALID)?;
                types.push_str(&declarations::emit(&unit)?);
                module.with_unit(&unit)
            }
            Family::Results => {
                if !payloads::uses_value_layout(&source, &selected)? {
                    return Err(INVALID.into());
                }
                let roots = payloads::result_inputs::compile(input, &selected)?.ok_or(INVALID)?;
                types.push_str(&roots.declarations()?);
                module.with_results(&roots.0)
            }
            Family::RecordOptions => {
                let unit = compile("llbc", input, &selected)?;
                record_options::check(&source, &selected)?;
                let checked = core_ir::record_options::Checked::new(&unit)?;
                types.push_str(&declarations::record_options(&checked)?);
                module.with_record_options(&checked)
            }
            Family::Products | Family::Payloads => {
                let live = if family == Family::Products {
                    payloads::compile_live_products(input, &selected)?
                } else {
                    if !payloads::uses_value_layout(&source, &selected)? {
                        return Err(INVALID.into());
                    }
                    let live = payloads::compile_live(input, &selected)?;
                    live.check_owned_results()?;
                    live
                };
                types.push_str(&live.section_declarations()?);
                module = live.append(module)?;
                continue;
            }
            Family::External => {
                let (unit, targets) = super::compile_standalone_external(input, &selected)?;
                if !targets.imports.is_empty()
                    || !targets.owned_imports.is_empty()
                    || !targets.wire_imports.is_empty()
                    || !targets.wire_fields.is_empty()
                {
                    return Err(INVALID.into());
                }
                let external = targets.external.as_ref().ok_or(INVALID)?;
                let effects = external
                    .capabilities
                    .iter()
                    .map(|e| e.id)
                    .collect::<Vec<_>>();
                types.push_str(&declarations::external_section(&unit)?);
                module.with_external(
                    &unit,
                    backend_js::CheckedExternalTargets {
                        roots: &external.roots,
                        effects: &effects,
                    },
                )
            }
            Family::Scalars => {
                if payloads::uses_value_layout(&source, &selected)? {
                    return Err("mixed scalar section requires a separate payload boundary".into());
                }
                let unit = compile("llbc", input, &selected)?;
                scalar_section(&unit)?;
                types.push_str(&declarations::emit(&unit)?);
                module.with_unit(&unit)
            }
        }
        .map_err(|e| e.to_string())?;
    }
    let order = manifest
        .exports
        .into_iter()
        .map(|e| e.name)
        .collect::<Vec<_>>();
    let output = module.finish(&order).map_err(|e| e.to_string())?;
    Ok(Some((output.source().to_owned(), types)))
}
