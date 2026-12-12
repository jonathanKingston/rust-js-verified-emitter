use crate::{
    llbc as l,
    llbc_unit::{revised_todo_leaves_fixture::read, source_records},
    scalar_core::owned_text::projected_mut::hash_change::apply,
};
#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn revised_renderer() {
    let source: l::Source = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let approved =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let records = source_records(
        &source,
        source.translated.pointer_width().unwrap(),
        &approved,
        true,
    )
    .unwrap();
    let caller = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("apply"))
        .unwrap();
    let app = source
        .translated
        .type_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("App"))
        .unwrap()
        .def_id;
    let sites = apply::delegated(&source, caller.def_id, app).unwrap();
    let d = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.def_id == sites.renderer)
        .unwrap();
    let (header, _, calls) = super::prefix(&source, d, &records, &approved).unwrap();
    assert_ne!(calls.found, calls.done);
    assert_eq!(header.required.missing_message, "Missing TodoMVC element");
    assert!(
        crate::llbc_unit::external::event_source::check_renderer(&source, d, &records, &approved)
            .is_err()
    );
}

// Keep declaration discovery by name confined to the extraction fixture.
fn refuses(target: &str, mutate: impl FnOnce(&mut Vec<serde_json::Value>)) {
    use crate::llbc_unit::revised_todo_leaves_fixture::function_body;
    let mut input = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    mutate(function_body(&mut input, &["todomvc", "view", target]));
    let source: l::Source = serde_json::from_value(input).unwrap();
    let approved =
        crate::llbc_host_capabilities::resolve(&source, &read("LLBC_REVISED_TODO_HOSTS")).unwrap();
    let records = source_records(
        &source,
        source.translated.pointer_width().unwrap(),
        &approved,
        true,
    )
    .unwrap();
    let d = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|d| d.item_meta.name.last().and_then(l::PathPart::ident) == Some("render"))
        .unwrap();
    assert!(
        super::prefix(&source, d, &records, &approved).is_err(),
        "accepted mutated {target}"
    );
}

#[test]
#[ignore = "requires unchanged revised TodoMVC LLBC and bindings"]
fn refuses_changed_result_flow_and_cleanup() {
    use serde_json::json;
    refuses("select_filter", |s| s.swap(22, 26));
    refuses("select_filter", |s| {
        s[26]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["fn_ptr"]["generics"]
            ["regions"][0] = json!({"Body":99999})
    });
    refuses("required", |s| {
        s[7]["kind"]["Call"]["call"]["args"][0]["Move"]["kind"]["Local"] = json!(2)
    });
    refuses("required", |s| {
        s[7]["kind"]["Call"]["on_unwind"]["statements"][0]["kind"]["Drop"]["place"]["kind"]["Local"] =
            json!(0)
    });
}
