use super::*;
use crate::{
    llbc as l, llbc_host_capabilities,
    llbc_unit::{PrivateDependencies, lower_configured},
};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};

fn generate(source: &l::Source, bindings: &[u8]) -> String {
    let witnesses = llbc_host_capabilities::resolve(source, bindings).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let word = c::Type::UInt(c::UInt::U32);
    let base = lower_configured(
        source,
        &[],
        profile,
        &witnesses,
        true,
        None,
        PrivateDependencies::default(),
    )
    .unwrap();
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("on_event"))
        .unwrap();
    let event = super::super::event_source::check(source, root, &base.records, &witnesses).unwrap();
    let mut lowered = lower_configured(
        source,
        &["mount".into()],
        profile,
        &witnesses,
        true,
        None,
        PrivateDependencies {
            callees: &event.renderer_callees(),
            hosts: &event.renderer_hosts(),
        },
    )
    .unwrap();
    let parent = lowered.records.ids[&event.dispatch.prefix.record];
    let input = c::Type::External(c::ExternalType::Record {
        record: parent,
        access: super::super::RW,
    });
    let readonly = c::Type::External(c::ExternalType::Record {
        record: parent,
        access: super::super::RO,
    });

    let root = c::FunctionId(lowered.functions.len());
    let mut entry = c::Function {
        parameters: vec![input, word],
        result: c::Type::Unit,
        blocks: vec![],
    };
    // The fixture exposes the readonly renderer through a checked App entry.
    lowered.functions.push(entry.clone());
    lowered.targets.external = Some(c::ExternalAbi {
        roots: vec![root],
        capabilities: vec![],
    });
    let checked_apply = event.append_render(&mut lowered).unwrap();
    let mut effects = Effects {
        function: root,
        capabilities: &mut lowered.capabilities,
        abi: lowered.targets.external.as_mut().unwrap(),
    };
    let share = effects.add(
        "share_fixture_app",
        c::ExternalEffect::ShareRecord { record: parent },
        &[input],
        readonly,
    );
    entry.blocks.push(c::Block {
        parameters: super::super::params(0, &[input, word]),
        instructions: vec![
            super::super::host(2, share, &[0]),
            super::super::word(3, 1),
            super::super::instruction(
                4,
                c::Operation::Compare {
                    ty: word,
                    op: c::Comparison::Equal,
                    left: c::ValueId(1),
                    right: c::ValueId(3),
                },
            ),
            super::super::call(5, checked_apply, &[2, 4]),
        ],
        terminator: c::Terminator::Return(c::ValueId(5)),
    });
    lowered.functions[root.0] = entry;
    emit(lowered, root, profile)
}

pub(in crate::llbc_unit::external) fn emit(
    lowered: LoweredLlbc<'_>,
    root: c::FunctionId,
    profile: c::PointerWidth,
) -> String {
    let (program, caps, targets) = lowered.into_artifacts();
    let external = targets.external.as_ref().unwrap();
    let unit = c::CompilationUnit::validate_with_external_hosts(
        program.functions,
        vec![c::Export {
            name: "render_fixture".into(),
            function: root,
        }],
        profile,
        program.records,
        program.enums,
        caps,
        external.clone(),
    )
    .unwrap();
    let imports: Vec<_> = targets
        .imports
        .iter()
        .map(|m| HostImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect();
    let owned: Vec<_> = targets
        .owned_imports
        .iter()
        .map(|m| CheckedOwnedRecordImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect();
    let wire_imports: Vec<_> = targets
        .wire_imports
        .iter()
        .map(|m| CheckedWireImport {
            capability: m.capability,
            specifier: &m.specifier,
            exported_name: &m.exported_name,
        })
        .collect();
    let fields: Vec<_> = targets
        .wire_fields
        .iter()
        .map(|f| WireFieldTarget {
            capability: f.capability,
            field: f.field,
        })
        .collect();
    let effects: Vec<_> = external
        .capabilities
        .iter()
        .map(|effect| effect.id)
        .collect();
    backend_js::lower_unit_with_external_targets(
        &unit,
        &imports,
        &owned,
        Some(CheckedWireTargets {
            imports: &wire_imports,
            fields: &fields,
        }),
        CheckedExternalTargets {
            roots: &external.roots,
            effects: &effects,
        },
    )
    .unwrap()
    .source()
    .to_owned()
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC and its actual generated DOM authority"]
fn unchanged_render_graph_compiles_through_core_and_oxc() {
    let original = std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(original).unwrap()).unwrap();
    let bindings = std::fs::read(bindings).unwrap();
    let first = generate(&source, &bindings);
    assert!(first.contains("as render_fixture"));
    assert_eq!(first, generate(&source, &bindings));
    if let Some(output) = std::env::var_os("LLBC_RENDER_FIXTURE_OUTPUT") {
        std::fs::write(output, first).unwrap();
    }
}

#[test]
#[ignore = "requires unchanged TodoMVC LLBC, authorized DOM bindings and generated legacy JS"]
fn unchanged_render_graph_matches_legacy_dom_traces() {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let original = std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap();
    let legacy = std::env::var_os("LLBC_RENDER_ACTUAL_LEGACY").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(original).unwrap()).unwrap();
    let js = generate(&source, &std::fs::read(bindings).unwrap());
    let mut node = Command::new("node")
        .args(["--input-type=module", "-e", include_str!("oracle.mjs")])
        .env("LLBC_RENDER_ACTUAL_LEGACY", legacy)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    node.stdin.take().unwrap().write_all(js.as_bytes()).unwrap();
    let result = node.wait_with_output().unwrap();
    assert!(
        result.status.success(),
        "renderer oracle failed: {}",
        String::from_utf8_lossy(&result.stderr)
    );
}
