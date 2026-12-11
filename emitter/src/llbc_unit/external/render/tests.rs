use super::*;
use crate::{
    llbc as l, llbc_host_capabilities,
    llbc_unit::{PrivateDependencies, lower_configured},
    scalar_core::{render_header as source_header, vectors::bounded_map::live_view},
};
use backend_js::{
    CheckedExternalTargets, CheckedOwnedRecordImport, CheckedWireImport, CheckedWireTargets,
    HostImport, WireFieldTarget,
};

fn generate(source: &l::Source, bindings: &[u8]) -> String {
    let witnesses = llbc_host_capabilities::resolve(source, bindings).unwrap();
    let host_id = |symbol| {
        witnesses
            .iter()
            .find(|entry| entry.symbol == symbol)
            .unwrap()
            .declaration
    };
    let named = |name| {
        source
            .translated
            .fun_decls
            .iter()
            .flatten()
            .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
            .unwrap()
    };
    let profile = source.translated.pointer_width().unwrap();
    let storage_host = host_id("dom_write_json");
    let word = c::Type::UInt(c::UInt::U32);
    let mut lowered = lower_configured(
        source,
        &["mount".into()],
        profile,
        &witnesses,
        true,
        None,
        PrivateDependencies {
            callees: &[],
            hosts: &[storage_host],
        },
    )
    .unwrap();
    let header_hosts = source_header::Hosts {
        query: host_id("dom_query"),
        hidden: host_id("dom_hidden"),
        checked: host_id("dom_set_checked"),
        number_text: host_id("dom_number_text"),
        text: host_id("dom_text"),
        set_attribute: host_id("dom_attribute"),
        first_child: host_id("dom_first_child"),
    };
    let authority = source_header::row::Authorities {
        header: &header_hosts,
        create: host_id("dom_create"),
        set_id: host_id("dom_id"),
        set_markup: host_id("dom_html"),
        set_value: host_id("dom_set_value"),
        focus: host_id("dom_focus"),
        item_id: host_id("dom_get_id"),
        append: host_id("dom_append"),
        insert_before: host_id("dom_insert_before"),
        next: host_id("dom_next_sibling"),
        remove: host_id("dom_remove"),
    };
    let view = live_view::certify(source, named("view")).unwrap();
    let render = named("render");
    let header =
        source_header::check(source, render, &view, &lowered.records, &header_hosts).unwrap();
    let tail =
        source_header::tail::check(source, render, &view, &header, &lowered.records).unwrap();
    let producers = source_header::row::producers(
        source,
        [named("new_row"), named("update_row")],
        &view,
        &header,
        &lowered.records,
        &authority,
    )
    .unwrap();
    let reconcile = source_header::row::reconcile::check(
        source,
        named("reconcile_row"),
        &view,
        &header,
        &producers,
        &lowered.records,
        &authority,
    )
    .unwrap();

    let checked_write = witnesses
        .iter()
        .find(|entry| entry.symbol == "dom_write_json")
        .unwrap();
    let apply = llbc_host_capabilities::apply::check(
        source,
        named("apply").def_id,
        render.def_id,
        checked_write,
        &lowered.records,
    )
    .unwrap();
    let parent = lowered.records.ids[&source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some("App"))
        .unwrap()
        .def_id];
    let field = apply.render_editing.field;
    let editing = c::Type::External(c::ExternalType::OptionalU32Observation {
        record: parent,
        field,
    });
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
    let renderer = append(
        Source {
            view: &view,
            header: &header,
            tail: &tail,
            producers: &producers,
            reconcile: &reconcile,
        },
        editing,
        &mut lowered,
    )
    .unwrap();
    let producer = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|declaration| declaration.def_id == apply.write.producer)
        .unwrap();
    let snapshot =
        crate::scalar_core::vectors::bounded_map::live_snapshot::certify(source, producer).unwrap();
    let checked_apply =
        super::super::apply::append(&apply, &snapshot, parent, renderer, &mut lowered).unwrap();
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
