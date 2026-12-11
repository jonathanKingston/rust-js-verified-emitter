use super::*;
use crate::llbc_unit::{PrivateDependencies, lower_configured};

#[test]
#[ignore = "requires the unchanged full TodoMVC Charon artifact and approved browser imports"]
fn unchanged_event_graph_links_live_dependencies() {
    let input = std::env::var_os("LLBC_RENDER_HEADER_ACTUAL").unwrap();
    let bindings = std::env::var_os("LLBC_RENDER_HEADER_BINDINGS").unwrap();
    let source: l::Source = serde_json::from_slice(&std::fs::read(input).unwrap()).unwrap();
    let approved =
        llbc_host_capabilities::resolve(&source, &std::fs::read(bindings).unwrap()).unwrap();
    let profile = source.translated.pointer_width().unwrap();
    let lowered = lower_configured(
        &source,
        &["mount".into()],
        profile,
        &approved,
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
        .find(|decl| decl.def_id == 110)
        .unwrap();
    let event = check(&source, root, &lowered.records, &approved).unwrap();
    assert_eq!(event.route_tag, 6);
    assert_eq!(event.dispatch.direct.len(), 6);
    assert_eq!(event.route.model_field, event.apply.save_model.field);
    assert_eq!(event.apply_declaration, 100);
    assert_eq!(event.snapshot.declaration().def_id, 126);
    assert_eq!(event.view.declaration().def_id, 124);
    assert_eq!(event.header.element, event.reconcile.element);
    assert_eq!(
        event.tail.reconcile.declaration,
        event.reconcile.declaration
    );
    assert_eq!(event.rows.new.element, event.reconcile.element);
}
