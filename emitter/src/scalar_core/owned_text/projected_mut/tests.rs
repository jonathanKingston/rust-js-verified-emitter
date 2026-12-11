use super::*;
use std::{fs, path::Path};

fn source(path: &Path) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

fn function(document: &Value, name: &str) -> l::Id {
    document["translated"]["fun_decls"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| {
            entry["item_meta"]["name"]
                .as_array()
                .and_then(|parts| parts.last())
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()["def_id"]
        .as_u64()
        .unwrap() as l::Id
}

fn run(doc: &Value, caller: l::Id, capture: usize, callee: l::Id) -> Result<Sites> {
    let source: l::Source = serde_json::from_value(doc.clone()).unwrap();
    check(&source, caller, capture, callee)
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC"]
fn retained_submit_captures_model_after_the_three_effects() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_ACTUAL").unwrap();
    let document = source(Path::new(&path));
    let statements =
        document["translated"]["fun_decls"][103]["body"]["Structured"]["body"]["statements"]
            .as_array()
            .unwrap();
    let capture = statements.iter().position(|row| row["id"] == 286).unwrap();
    let sites = run(&document, 103, capture, 114).unwrap();
    assert_eq!(sites.field, 0);
    assert_eq!(sites.parent, 1);
    assert_eq!(statements[sites.reserve]["id"], 287);
    assert_eq!(statements[sites.string_view]["id"], 299);
    assert_eq!(statements[sites.activate]["id"], 309);
    assert_eq!(statements[sites.end - 1]["id"], 314);
    let calls: Vec<_> = statements[..sites.capture]
        .iter()
        .filter_map(|row| row["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"].as_u64())
        .collect();
    assert_eq!(calls, [75, 128, 68]);
}

#[test]
#[ignore = "requires pinned Charon extraction of the Rust projected reservation fixture"]
fn fresh_projected_reservation_refuses_forged_places_cleanup_and_scope() {
    let path = std::env::var_os("LLBC_SUBMIT_RESERVATION_FIXTURE").unwrap();
    let mut document = source(Path::new(&path));
    let caller = function(&document, "submit");
    let callee = function(&document, "change");
    let rows_path = format!("/translated/fun_decls/{caller}/body/Structured/body/statements");
    let rows = document.pointer(&rows_path).unwrap().as_array().unwrap();
    let capture = rows
        .iter()
        .position(|row| {
            row["kind"]["Assign"][1]["Ref"]["kind"] == "Mut"
                && row["kind"]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1]
                    .get("Field")
                    .is_some()
        })
        .unwrap();
    let sites = run(&document, caller, capture, callee).unwrap();
    let controls = [
        (
            capture,
            "/kind/Assign/1/Ref/place/kind/Projection/1/Field/1",
            json!(99),
        ),
        (
            capture,
            "/kind/Assign/1/Ref/ptr_metadata/Const/Untagged/kind/Adt/0",
            json!(1),
        ),
        (sites.reserve, "/kind/Assign/1/Ref/kind", json!("Mut")),
        (
            sites.string_view,
            "/kind/Call/call/func/Regular/generics/regions/0/Body",
            json!(10000),
        ),
        (
            sites.string_view,
            "/kind/Call/on_unwind/statements/1/kind/StorageDead",
            json!(1),
        ),
        (
            sites.activate,
            "/kind/Call/on_unwind/statements/0/kind/Drop/kind",
            json!("Always"),
        ),
        (
            sites.activate,
            "/kind/Call/on_unwind/statements/0/kind/Drop/on_unwind/statements/2/kind",
            json!("UnwindResume"),
        ),
        (
            sites.activate,
            "/kind/Call/call/func/Regular/kind/Fun",
            json!(99999),
        ),
        (sites.end - 1, "/kind", json!({"StorageDead":1})),
    ];
    for (row, path, value) in controls {
        let pointer = format!("{rows_path}/{row}{path}");
        let old = std::mem::replace(document.pointer_mut(&pointer).unwrap(), value);
        assert!(
            run(&document, caller, capture, callee).is_err(),
            "{pointer}"
        );
        *document.pointer_mut(&pointer).unwrap() = old;
    }
    let title_death = format!("{rows_path}/{}/kind", capture - 4);
    let title =
        document.pointer(&title_death).unwrap()["Borrowck"]["FakeRead"]["kind"]["Local"].clone();
    assert!(title.is_number());
    let old = std::mem::replace(
        document.pointer_mut(&title_death).unwrap(),
        json!({"StorageDead":title}),
    );
    assert_eq!(run(&document, caller, capture, callee), Err(ESCAPE.into()));
    *document.pointer_mut(&title_death).unwrap() = old;

    let capture_place = document
        .pointer(&format!("{rows_path}/{capture}/kind/Assign/0"))
        .unwrap()
        .clone();
    document
        .pointer_mut(&rows_path)
        .unwrap()
        .as_array_mut()
        .unwrap()
        .insert(
            sites.end,
            json!({"kind":{"Borrowck":{"FakeRead":capture_place}}}),
        );
    assert_eq!(run(&document, caller, capture, callee), Err(ESCAPE.into()));
}
