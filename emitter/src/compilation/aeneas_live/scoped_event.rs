//! Emit a selected verified event arm behind a focused test wrapper.
use super::Registry;
use crate::{
    aeneas_drain::LayoutTables,
    aeneas_event_prefix::CheckedDispatch,
    external_core::{RW, U32},
};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};
use core_ir as c;

pub(crate) fn emit(
    mut registry: Registry<'_>,
    dispatch: &CheckedDispatch,
    root: c::FunctionId,
    export: &str,
    stem: &str,
    output_env: &str,
) {
    let record_ids = registry.record_ids;
    let enum_ids = registry.enum_ids;
    let layouts = LayoutTables {
        record_ids,
        enum_ids,
        records: &registry.program.records,
        enums: &registry.program.enums,
    };
    let (app, event) = dispatch.resolve_layouts(&layouts).unwrap();
    let app = c::Type::External(c::ExternalType::Record {
        record: app,
        access: RW,
    });
    let wrapper = c::FunctionId(registry.program.functions.len());
    registry.program.functions.push(c::Function {
        parameters: vec![app, U32],
        result: c::Type::Unit,
        blocks: vec![c::Block {
            parameters: vec![(c::ValueId(0), app), (c::ValueId(1), U32)],
            instructions: vec![
                crate::external_core::instruction(
                    2,
                    c::Operation::Record {
                        record: event,
                        fields: vec![c::ValueId(1)],
                    },
                ),
                crate::external_core::call(3, root, &[0, 2]),
            ],
            terminator: c::Terminator::Return(c::ValueId(3)),
        }],
    });
    let mut abi = registry.targets.external.take().unwrap();
    abi.roots.push(wrapper);
    let effects = abi
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect::<Vec<_>>();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        registry.program.functions,
        vec![c::Export {
            name: export.into(),
            function: wrapper,
        }],
        registry.profile,
        registry.program.records,
        registry.program.enums,
        registry.capabilities,
        abi.clone(),
    )
    .unwrap();
    let targets = registry.targets;
    let imports = targets
        .imports
        .iter()
        .map(|binding| HostImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let owned = targets
        .owned_imports
        .iter()
        .map(|binding| CheckedOwnedRecordImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let wire = targets
        .wire_imports
        .iter()
        .map(|binding| CheckedWireImport {
            capability: binding.capability,
            specifier: &binding.specifier,
            exported_name: &binding.exported_name,
        })
        .collect::<Vec<_>>();
    let fields = targets
        .wire_fields
        .iter()
        .map(|field| WireFieldTarget {
            capability: field.capability,
            field: field.field,
        })
        .collect::<Vec<_>>();
    let generated = backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &abi.roots,
            effects: &effects,
        },
    )
    .unwrap();
    let declarations = crate::declarations::emit(&unit).unwrap();
    if let Some(out) = std::env::var_os(output_env) {
        let out = std::path::PathBuf::from(out);
        std::fs::write(out.join(format!("{stem}.mjs")), generated.source()).unwrap();
        std::fs::write(out.join(format!("{stem}.d.mts")), declarations).unwrap();
    }
}
