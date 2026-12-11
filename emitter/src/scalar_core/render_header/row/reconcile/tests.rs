use super::super::tests::{check_input, function, load, named};
use super::*;

#[test]
#[ignore = "requires frozen TodoMVC LLBC and the authorized original checked bindings"]
fn original_reconcile_keeps_candidate_paths_and_fresh_id_reads() {
    let (input, bindings) = load();
    check_input(
        &input,
        &bindings,
        |source, view, header, records, hosts, producers| {
            let witness = check(
                source,
                named(source, "reconcile_row"),
                view,
                header,
                &producers,
                records,
                hosts,
            )?;
            assert_eq!(
                (
                    witness.declaration,
                    witness.element,
                    witness.task,
                    witness.id_field
                ),
                (133, 6, 19, 0)
            );
            assert_eq!(witness.id_reads, [3902, 3909, 3917, 4069]);
            assert_eq!(
                [
                    witness.item_id,
                    witness.skip_next,
                    witness.remove,
                    witness.insert_before,
                    witness.same_next,
                    witness.append
                ]
                .map(|role| (
                    role.site.statement,
                    role.site.declaration,
                    role.host
                )),
                [
                    (3895, 64, 40),
                    (4043, 60, 36),
                    (4057, 61, 37),
                    (3946, 58, 34),
                    (4014, 60, 36),
                    (4094, 57, 33)
                ]
            );
            assert_eq!(
                [
                    witness.insert_new,
                    witness.insert_update,
                    witness.same_update,
                    witness.append_new,
                    witness.append_update
                ]
                .map(|role| (role.statement, role.declaration)),
                [
                    (3925, 131),
                    (3969, 132),
                    (3999, 132),
                    (4077, 131),
                    (4115, 132)
                ]
            );
            Ok(())
        },
    )
    .unwrap();
}

fn change_row(body: &mut Value, site: l::Id) -> Option<&mut Value> {
    for row in body["statements"].as_array_mut()? {
        if row["id"] == site {
            return Some(row);
        }
        let kind = &mut row["kind"];
        if kind.get("Loop").is_some() {
            if let Some(found) = change_row(&mut kind["Loop"], site) {
                return Some(found);
            }
        } else if let Some(branches) = kind
            .pointer_mut("/Switch/branches")
            .and_then(Value::as_array_mut)
        {
            for branch in branches {
                if let Some(found) = change_row(branch, site) {
                    return Some(found);
                }
            }
        }
    }
    None
}

#[test]
#[ignore = "requires frozen TodoMVC LLBC for precisely positioned hostile controls"]
fn reconcile_refuses_hoisted_id_wrong_optional_arm_and_altered_host_trace() {
    let (input, bindings) = load();
    for (site, path, value) in [
        (3882, "/kind/Break", json!(1)),
        (
            3884,
            "/kind/Assign/1/Use/0/Move/kind/Projection/1/Field/0",
            json!(0),
        ),
        (
            3909,
            "/kind/Assign/1/Use/0/Copy/0/kind",
            json!({"Local":21}),
        ),
        (4065, "/kind/Switch/data/fallback", json!(0)),
        (3903, "/kind/Assign/1/BinaryOp/0", json!("Le")),
        (
            3909,
            "/kind/Assign/1/Use/0/Copy/0/kind/Projection/1/Field/1",
            json!(2),
        ),
        (3912, "/kind/Assign/1/BinaryOp/0", json!("Gt")),
        (3917, "/kind/Assign/1/Use/0/Copy/1", Value::Null),
        (3946, "/kind/Call/call/func/Regular/kind/Fun", json!(57)),
        (3999, "/kind/Call/call/func/Regular/kind/Fun", json!(131)),
        (4014, "/kind/Call/call/func/Regular/kind/Fun", json!(59)),
        (
            4043,
            "/kind/Call/on_unwind/statements/0/kind/StorageDead",
            json!(1),
        ),
        (4057, "/kind/Call/call/func/Regular/kind/Fun", json!(64)),
        (4062, "/kind/StorageDead", json!(4)),
        (4064, "/kind/Continue", json!(1)),
        (4121, "/kind/Assign/1/Aggregate/0/Adt/1", json!(1)),
    ] {
        let mut mutation = input.clone();
        let body = &mut function(&mut mutation, 133)["body"]["Structured"]["body"];
        *change_row(body, site).unwrap().pointer_mut(path).unwrap() = value;
        let outcome = check_input(
            &mutation,
            &bindings,
            |source, view, header, records, hosts, producers| {
                check(
                    source,
                    named(source, "reconcile_row"),
                    view,
                    header,
                    &producers,
                    records,
                    hosts,
                )
                .map(|_| ())
            },
        );
        assert!(
            outcome.is_err(),
            "accepted changed reconcile source site {site}{path}"
        );
    }
}
