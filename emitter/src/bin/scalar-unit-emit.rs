//! Compile either scalar frontend into a complete AST-built ES module.
use std::{env, fs, path::Path};
fn run() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = env::args().skip(1).collect();
    let usage = "usage: scalar-unit-emit llbc|aeneas INPUT MANIFEST.json OUTPUT.mjs [--host-bindings BINDINGS.json [--wire-views [--external-views]]] or scalar-unit-emit llbc INPUT MANIFEST.json OUTPUT.mjs --owned-payloads";
    let [frontend, input, manifest, output, options @ ..] = args.as_slice() else {
        return Err(usage.into());
    };
    let input = fs::read(input)?;
    let manifest = fs::read(manifest)?;
    use llbc_emit_js::compilation::{self, HostTargets};
    // An owned public sum is not the private Core sum layout. Keep the
    // selected codecs with their unit, outside every hosted/live-view mode.
    if frontend == "llbc" && matches!(options, [flag] if flag == "--owned-payloads") {
        let path = Path::new(output);
        if path.extension().is_none_or(|ext| ext != "mjs") {
            return Err("expected .mjs output".into());
        }
        let owned = compilation::payloads::compile(&input, &manifest)?;
        let js = owned.emit()?;
        let types = owned.declarations()?;
        llbc_emit_js::publication::write_new(&[
            (path.with_extension("d.mts"), types),
            (path.to_owned(), js),
        ])?;
        return Ok(());
    }
    let (unit, mappings, wire) = match options {
        [] => (
            compilation::compile(frontend, &input, &manifest)?,
            HostTargets::default(),
            false,
        ),
        [flag, bindings] if frontend == "aeneas" && flag == "--host-bindings" => {
            let (unit, targets) =
                compilation::compile_hosted_aeneas(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        [flag, bindings] if frontend == "llbc" && flag == "--host-bindings" => {
            let (unit, imports) =
                compilation::compile_hosted_llbc(&input, &manifest, &fs::read(bindings)?)?;
            (
                unit,
                HostTargets {
                    imports,
                    ..HostTargets::default()
                },
                false,
            )
        }
        [flag, bindings, views]
            if frontend == "llbc" && flag == "--host-bindings" && views == "--wire-views" =>
        {
            let (unit, targets) =
                compilation::compile_hosted_llbc_wire(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        [flag, bindings, views, external]
            if frontend == "llbc"
                && flag == "--host-bindings"
                && views == "--wire-views"
                && external == "--external-views" =>
        {
            let (unit, targets) =
                compilation::compile_hosted_llbc_external(&input, &manifest, &fs::read(bindings)?)?;
            (unit, targets, true)
        }
        _ => return Err(usage.into()),
    };
    let imports = mappings
        .imports
        .iter()
        .map(|mapping| backend_js::HostImport {
            capability: mapping.capability,
            specifier: &mapping.specifier,
            exported_name: &mapping.exported_name,
        })
        .collect::<Vec<_>>();
    let module = if wire {
        let wire_imports = mappings
            .wire_imports
            .iter()
            .map(|mapping| backend_js::CheckedWireImport {
                capability: mapping.capability,
                specifier: &mapping.specifier,
                exported_name: &mapping.exported_name,
            })
            .collect::<Vec<_>>();
        let fields = mappings
            .wire_fields
            .iter()
            .map(|field| backend_js::WireFieldTarget {
                capability: field.capability,
                field: field.field,
            })
            .collect::<Vec<_>>();
        let owned_imports = mappings
            .owned_imports
            .iter()
            .map(|mapping| backend_js::CheckedOwnedRecordImport {
                capability: mapping.capability,
                specifier: &mapping.specifier,
                exported_name: &mapping.exported_name,
            })
            .collect::<Vec<_>>();
        let wire = Some(backend_js::CheckedWireTargets {
            imports: &wire_imports,
            fields: &fields,
        });
        if let Some(external) = &mappings.external {
            let effects = external
                .capabilities
                .iter()
                .map(|entry| entry.id)
                .collect::<Vec<_>>();
            backend_js::lower_unit_with_external_targets(
                &unit,
                &imports,
                &owned_imports,
                wire,
                backend_js::CheckedExternalTargets {
                    roots: &external.roots,
                    effects: &effects,
                },
            )?
        } else {
            backend_js::lower_unit_with_checked_host_targets(&unit, &imports, &owned_imports, wire)?
        }
    } else {
        backend_js::lower_unit_with_checked_text_imports(&unit, &imports)?
    };
    let declarations = llbc_emit_js::declarations::emit(&unit)?;
    fs::write(output, module.source())?;
    fs::write(Path::new(&output).with_extension("d.mts"), declarations)?;
    Ok(())
}
fn main() {
    if let Err(error) = run() {
        eprintln!("scalar unit refused: {error}");
        std::process::exit(1)
    }
}
