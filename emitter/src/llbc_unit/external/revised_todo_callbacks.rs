//! Keep the real revised extraction separate from the original pinned
//! callback cohort. The same isolated observation adapters exercise both.
use super::*;
use crate::llbc_unit::{
    registration,
    revised_todo_leaves_fixture::{function_body, read},
    source_records,
};
use serde_json::{Value, json};

#[test]
#[ignore = "requires the original revised extraction"]
fn revised_todo_submit_source_and_captures() {
    submit::tests::revised_source_and_captures()
}

#[test]
#[ignore = "requires the original revised extraction"]
fn revised_todo_submit_observer() {
    apply::tests::revised_observer()
}

mod selector;

fn check(input: Value, bindings: &[u8]) -> Result<()> {
    let source: l::Source = serde_json::from_value(input).unwrap();
    let approved = crate::llbc_host_capabilities::resolve(&source, bindings)?;
    let records = source_records(&source, source.translated.pointer_width()?, &approved, true)?;
    let root = source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|f| f.item_meta.name.last().and_then(l::PathPart::ident) == Some("mount"))
        .unwrap();
    let plan = registration::check(&source, root, &records, bindings)?;
    Registered::check(&source, &plan, &records, &approved)?;
    Ok(())
}

#[test]
#[ignore = "requires the original revised extraction"]
fn revised_todo_submit_refusals() {
    let doc: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    check(doc.clone(), &bindings).unwrap();
    for (function, row, path, bad) in [
        ("add", 4, "/Call/call/args/0/Move/kind/Local", json!(2)),
        ("add", 12, "/Call/call/func/Regular/kind/Fun", json!(999999)),
        ("add", 19, "/Call/call/args/0/Move/kind/Local", json!(4)),
        (
            "add",
            25,
            "/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(1),
        ),
        (
            "add",
            34,
            "/Call/on_unwind/statements/0/kind/Drop/place/kind/Local",
            json!(5),
        ),
        (
            "add",
            42,
            "/Switch/branches/0/statements/15/kind/Call/call/args/1/Const/Untagged/kind/Bool",
            json!(false),
        ),
        ("add", 45, "/Drop/kind", json!("Unconditional")),
        ("apply", 3, "/Switch/data/fallback", json!(1)),
        (
            "apply",
            3,
            "/Switch/branches/0/statements/3/kind/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(1),
        ),
        (
            "apply",
            3,
            "/Switch/branches/0/statements/5/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (
            "apply",
            8,
            "/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(1),
        ),
        (
            "apply",
            9,
            "/Assign/1/Ref/place/kind/Projection/0/kind/Local",
            json!(6),
        ),
        ("apply", 14, "/Call/call/args/0/Move/kind/Local", json!(5)),
        ("apply", 14, "/Call/call/args/1/Move/kind/Local", json!(8)),
        ("apply", 15, "/StorageDead", json!(8)),
    ] {
        let mut input = doc.clone();
        let body = function_body(&mut input, &["todomvc", function]);
        let slot = body[row]["kind"]
            .pointer_mut(path)
            .unwrap_or_else(|| panic!("{function} {row} {path}"));
        assert_ne!(*slot, bad);
        *slot = bad;
        assert!(
            check(input, &bindings).is_err(),
            "accepted {function} {row} {path}"
        );
    }
}

#[test]
#[ignore = "requires the revised app's checked callback bodies"]
fn revised_todo_event_bodies() {
    let original: Value = serde_json::from_slice(&read("LLBC_REVISED_TODO")).unwrap();
    let bindings = read("LLBC_REVISED_TODO_HOSTS");
    check(original.clone(), &bindings).unwrap();
    for (handler, statement, arg) in [("change", 8, 1), ("click", 18, 0), ("begin_edit", 16, 0)] {
        let mut input = original.clone();
        let body = function_body(&mut input, &["todomvc", handler]);
        let a = &mut body[statement]["kind"]["Call"]["call"]["args"][arg]["Move"]["kind"]["Local"];
        assert!(a.as_u64().is_some_and(|id| id > 2));
        *a = json!(2);
        assert!(
            check(input, &bindings).is_err(),
            "substituted {handler} input"
        );
    }
    // Match succeeded. The next call narrows the receiver. Both arms,
    // their returns and the late key read are original LLBC positions.
    for (row, path, bad) in [
        (7, "/Call/call/func/Regular/kind/Fun", json!(0)),
        (7, "/Call/call/args/0/Move/kind/Local", json!(2)),
        (7, "/Call/on_unwind/statements/0/kind/StorageDead", json!(1)),
        (
            9,
            "/Switch/data/scrutinee/Discriminant/kind/Local",
            json!(9),
        ),
        (9, "/Switch/data/fallback", json!(0)),
        (
            9,
            "/Switch/branches/0/statements/1/kind/StorageDead",
            json!(9),
        ),
        (
            9,
            "/Switch/branches/0/statements/8/kind",
            json!("UnwindResume"),
        ),
        (
            9,
            "/Switch/branches/1/statements/1/kind/Assign/1/Use/0/Move/kind/Projection/1/Field/0",
            json!(0),
        ),
        (
            9,
            "/Switch/branches/1/statements/3/kind/Assign/1/Ref/place/kind/Local",
            json!(2),
        ),
        (
            9,
            "/Switch/branches/1/statements/4/kind/Call/call/args/0/Move/kind/Local",
            json!(11),
        ),
        (
            9,
            "/Switch/branches/1/statements/6/kind/StorageDead",
            json!(10),
        ),
        (
            9,
            "/Switch/branches/1/statements/8/kind/StorageDead",
            json!(12),
        ),
        (
            9,
            "/Switch/branches/1/statements/24/kind/Drop/place/kind/Local",
            json!(10),
        ),
    ] {
        let mut input = original.clone();
        let keyboard = function_body(&mut input, &["todomvc", "keyboard"]);
        let rows = &mut keyboard[7]["kind"]["Switch"]["branches"][0]["statements"][8]["kind"]["Switch"]
            ["branches"][0]["statements"];
        let slot = rows[row]["kind"]
            .pointer_mut(path)
            .unwrap_or_else(|| panic!("missing {row} {path}"));
        assert_ne!(*slot, bad);
        *slot = bad;
        assert!(check(input, &bindings).is_err(), "accepted {row} {path}");
    }
}
