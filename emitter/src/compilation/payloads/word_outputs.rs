//! Aeneas supplies all control flow and payload expressions. Authenticate
//! the public spelling that its positional constructor arguments erase
//! against the paired Charon signature. Do not translate a Charon body.
use super::*;
use crate::aeneas_core;

const INVALID: &str = "Aeneas payload output disagrees with Rust signature or nominal layout";

pub(super) fn labels(
    mut ctx: Context<'_>,
    ns: &str,
    nominal: String,
    outer: c::RecordId,
    records: &mut [c::RecordLayout],
) -> Result<()> {
    if ctx.nominal.len() != 1
        || ctx.sums.get(&outer) != Some(&Sum::Tagged)
        || outer.0 + 1 != ctx.records.len()
        || ctx.records.len() != records.len()
        || !ctx.enums.layouts.is_empty()
        || !ctx.tuples.is_empty()
    {
        return Err(INVALID.into());
    }
    let (&decl, &layout) = ctx.nominal.first_key_value().ok_or(INVALID)?;
    let data = &ctx.source.translated;
    let rust = data
        .type_decls
        .get(decl)
        .and_then(Option::as_ref)
        .ok_or(INVALID)?;
    if layout != outer
        || aeneas_core::qualified_rust_path(ns, &data.crate_name, &rust.item_meta.name)
            != Some(nominal)
    {
        return Err(INVALID.into());
    }

    // Charon registers child records first. The functional document
    // numbers its outer sum zero and each child by constructor index + 1.
    let variants = ctx.records.pop().ok_or(INVALID)?.fields;
    let (sum, children) = records.split_first_mut().ok_or(INVALID)?;
    if variants.len() != outer.0 || sum.fields.len() != variants.len() {
        return Err(INVALID.into());
    }
    for (i, (slot, child)) in variants.iter().zip(ctx.records).enumerate() {
        let field = &sum.fields[i];
        let row = &mut children[i];
        if slot.name != field.name
            || slot.ty != Type::Option(c::OptionPayload::Record(c::RecordId(i)))
            || row
                .fields
                .iter()
                .map(|x| x.ty)
                .ne(child.fields.iter().map(|x| x.ty))
        {
            return Err(INVALID.into());
        }
        *row = child;
    }
    Ok(())
}

pub fn compile_aeneas(input: &[u8], spec: &[u8]) -> Result<Unit> {
    let mut manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err("expected a single payload output export".into());
    };
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars) || export.function != 0 {
        return Err("invalid payload output boundary".into());
    }
    backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    let (source, nominal, mut program) = aeneas_core::word_outputs::lower(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let [function] = program.functions.as_slice() else {
        return Err(INVALID.into());
    };
    let names = result_roots(&manifest.roots)?;
    let (ns, _) = root.split_once('.').ok_or(INVALID)?;
    let ns = ns.to_owned();
    let roots = std::mem::replace(&mut manifest.roots, names);
    let mut ctx = prepare(&source, &manifest, false)?;
    let [Work::Source(id)] = ctx.queue.as_slice() else {
        return Err(INVALID.into());
    };
    if aeneas_core::qualified_rust_declaration(&ns, &source, *id).as_ref() != roots.first() {
        return Err(INVALID.into());
    }
    let (args, result) = ctx.signature(ctx.function(*id)?)?;
    let Ty::Owned(Type::Record(outer)) = result else {
        return Err(INVALID.into());
    };
    if args
        .iter()
        .copied()
        .ne(function.parameters.iter().copied().map(Ty::Owned))
        || function.result != Type::Record(c::RecordId(0))
        || !program.enums.is_empty()
    {
        return Err(INVALID.into());
    }
    labels(ctx, &ns, nominal, outer, &mut program.records)?;
    finish(program, &export.name)
}

fn finish(program: crate::compilation::Program, name: &str) -> Result<Unit> {
    let core = c::CompilationUnit::validate_with_hosts(
        program.functions,
        vec![c::Export {
            name: name.to_owned(),
            function: c::FunctionId(0),
        }],
        c::Boundary::CheckedRustScalars,
        c::PointerWidth::Bits64,
        program.records,
        vec![],
        vec![],
    )
    .map_err(|e| e.to_string())?;
    let unit = Unit {
        core,
        sums: BTreeMap::from([(c::RecordId(0), Sum::Tagged)]),
    };
    unit.check_boundary(false)?;
    Ok(unit)
}

/// Charon registers the sum after its rows and the enclosing product last.
/// Restore the field labels only after checking both signatures, the two
/// nominal identities and the product's one edge into that exact sum.
pub fn compile_record(input: &[u8], spec: &[u8]) -> Result<Unit> {
    let mut manifest = checked_manifest(spec)?;
    let ([root], [export]) = (manifest.roots.as_slice(), manifest.exports.as_slice()) else {
        return Err(INVALID.into());
    };
    if !matches!(manifest.boundary, super::super::BoundarySpec::Scalars) || export.function != 0 {
        return Err(INVALID.into());
    }
    backend_js::validate_export_name(&export.name).map_err(|e| e.to_string())?;
    let parts = aeneas_core::word_outputs::product(
        input,
        &manifest.roots,
        manifest.source_artifacts.as_ref(),
    )?;
    let mut program = parts.program;
    let [caller, callee] = program.functions.as_slice() else {
        return Err(INVALID.into());
    };
    let ns = root.split_once('.').ok_or(INVALID)?.0.to_owned();
    let names = [root.clone(), parts.helper];
    let mut plain = result_roots(&names)?;
    plain.pop();
    manifest.roots = plain;
    let source = &parts.source;
    let mut ctx = prepare(source, &manifest, false)?;
    let [Work::Source(id)] = ctx.queue.as_slice() else {
        return Err(INVALID.into());
    };
    let mut helpers = source.translated.fun_decls.iter().flatten().filter(|d| {
        d.item_meta.is_local
            && d.item_meta.name.len() == 2
            && aeneas_core::qualified_rust_declaration(&ns, source, d.def_id).as_ref()
                == Some(&names[1])
    });
    let function = helpers.next().ok_or(INVALID)?;
    if helpers.next().is_some()
        || aeneas_core::qualified_rust_declaration(&ns, source, *id).as_ref() != Some(&names[0])
    {
        return Err(INVALID.into());
    }
    let (params, output) = ctx.signature(ctx.function(*id)?)?;
    let (args, result) = ctx.signature(function)?;
    let (Ty::Owned(Type::Record(last)), Ty::Owned(Type::Record(sum))) = (output, result) else {
        return Err(INVALID.into());
    };
    if !program.enums.is_empty()
        || last.0 + 1 != program.records.len()
        || sum.0 + 1 != last.0
        || ctx.records.len() != program.records.len()
        || ctx.nominal.len() != 2
        || ctx.sums.len() != 1
        || caller.result != Type::Record(last)
        || callee.result != Type::Record(c::RecordId(0))
        || params
            .into_iter()
            .ne(caller.parameters.iter().copied().map(Ty::Owned))
        || args
            .into_iter()
            .ne(callee.parameters.iter().copied().map(Ty::Owned))
    {
        return Err(INVALID.into());
    }
    let key = ctx
        .nominal
        .iter()
        .find_map(|(key, &value)| (value == last).then_some(*key))
        .ok_or(INVALID)?;
    let rust = source
        .translated
        .type_decls
        .get(key)
        .and_then(Option::as_ref)
        .ok_or(INVALID)?;
    if aeneas_core::qualified_rust_path(&ns, &source.translated.crate_name, &rust.item_meta.name)
        != Some(parts.product)
    {
        return Err(INVALID.into());
    }
    ctx.nominal.remove(&key);
    let mut actual = ctx.records.pop().ok_or(INVALID)?;
    for field in &mut actual.fields {
        if field.ty == Type::Record(sum) {
            field.ty = Type::Record(c::RecordId(0));
        }
    }
    let (product, payload) = program.records.split_last_mut().ok_or(INVALID)?;
    if actual != *product {
        return Err(INVALID.into());
    }
    labels(ctx, &ns, parts.nominal, sum, payload)?;
    finish(program, &export.name)
}
