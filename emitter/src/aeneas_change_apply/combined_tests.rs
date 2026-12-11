use super::*;
use crate::{
    aeneas_apply, aeneas_click, aeneas_double_click,
    aeneas_event_prefix::{Arm, BoundArm, Role},
    aeneas_hash_change, aeneas_indexed_removal, aeneas_submit,
};

fn append_submit<'a>(
    dispatch: &'a aeneas_event_prefix::CheckedDispatch,
    apply: &RegistryApply,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> BoundArm<'a> {
    let role = input("AENEAS_SUBMIT_ROLE");
    let trusted_role = input("AENEAS_SUBMIT_ROLE_TRUSTED");
    let hosts = input("AENEAS_SUBMIT_HOSTS");
    let trusted_hosts = input("AENEAS_SUBMIT_HOSTS_TRUSTED");
    aeneas_submit::append(
        dispatch,
        Replay {
            witness: &role,
            trusted: &trusted_role,
        },
        Replay {
            witness: &hosts,
            trusted: &trusted_hosts,
        },
        apply,
        files,
        registry,
    )
    .unwrap()
}

fn assert_dispatch_controls(
    dispatch: &aeneas_event_prefix::CheckedDispatch,
    registry: &mut Registry<'_>,
    arms: &[BoundArm<'_>],
) {
    let refuse = |registry: &mut Registry<'_>, arms: &[BoundArm<'_>]| {
        let before = registry.program.functions.len();
        let result = dispatch.append_to(registry, arms).unwrap_err();
        assert_eq!(registry.program.functions.len(), before);
        assert!(!registry.declarations.contains_key(dispatch.declaration()));
        assert!(
            !registry
                .targets
                .external
                .as_ref()
                .unwrap()
                .roots
                .contains(&c::FunctionId(before))
        );
        result
    };
    assert_eq!(
        refuse(registry, arms),
        "Aeneas dispatch requires every independently checked live arm"
    );
    let bind = |i: usize| BoundArm {
        source: arms[i].source,
        function: arms[i].function,
    };
    let invalid = "invalid private Aeneas live arm binding";
    assert_eq!(refuse(registry, &[bind(0), bind(0)]), invalid);
    assert_eq!(
        refuse(
            registry,
            &[
                bind(0),
                BoundArm {
                    source: arms[1].source,
                    function: arms[0].function
                }
            ]
        ),
        invalid
    );
    let role = |tag, literal| Arm {
        tag,
        constructor: arms[0].source.constructor.clone(),
        role: match &arms[0].source.role {
            Role::Direct { callee, .. } => Role::Direct {
                callee: callee.clone(),
                literal,
            },
            _ => panic!("original direct action"),
        },
    };
    let unknown = role(u32::MAX, None);
    let mutated = role(arms[0].source.tag, Some(false));
    for forged in [&unknown, &mutated] {
        assert_eq!(
            refuse(
                registry,
                &[BoundArm {
                    source: forged,
                    function: arms[0].function
                }]
            ),
            invalid
        );
    }
    let test_id = arms[0].function;
    let result = registry.program.functions[test_id.0].result;
    registry.program.functions[test_id.0].result = c::Type::Bool;
    assert_eq!(refuse(registry, &[bind(0)]), invalid);
    registry.program.functions[test_id.0].result = result;
}

#[test]
#[ignore = "requires pinned unchanged Aeneas and independently checked live Click/Submit/Change inputs"]
fn existing_click_joins_submit_and_change() {
    emit_combined(Checkpoint::Click);
}

#[test]
#[ignore = "requires the original checked HashChange witness and combined event inputs"]
fn existing_hash_change_joins_the_combined_browser_registry() {
    emit_combined(Checkpoint::HashChange);
}

#[test]
#[ignore = "requires the retained exact begin_edit source and combined event inputs"]
fn existing_double_click_joins_the_combined_browser_registry() {
    emit_combined(Checkpoint::DoubleClick);
}

enum Checkpoint {
    Click,
    HashChange,
    DoubleClick,
}

fn emit_combined(checkpoint: Checkpoint) {
    let include_hash = !matches!(checkpoint, Checkpoint::Click);
    let hash_roots = ["TodoMvcModel.js_dom.hash", "TodoMvcModel.js_dom.text_eq"];
    let roots = if include_hash { &hash_roots[..] } else { &[] };
    with_live_change(
        roots,
        |change, files, mut registry, live_apply, linked_change| {
            let dispatch = change.checked_dispatch();
            let submit = append_submit(dispatch, &live_apply, files, &mut registry);
            let live = input("AENEAS_LIVE_APPLY_WITNESS");
            let apply = aeneas_apply::prepare(&live, &live, files).unwrap();
            let removal_bytes = input("AENEAS_COMBINED_REMOVAL_WITNESS");
            let removal = aeneas_indexed_removal::prepare(
                &removal_bytes,
                &removal_bytes,
                aeneas_set_all::SourceFiles {
                    lean: files.lean,
                    llbc: files.llbc,
                    lean_object: files.lean_object,
                },
            )
            .unwrap();
            let click = input("AENEAS_COMBINED_CLICK_WITNESS");
            let trusted = input("AENEAS_COMBINED_CLICK_TRUSTED");
            let mut wrong: Value = serde_json::from_slice(&click).unwrap();
            wrong["targetId"] = json!("TodoMvcModel.matches");
            let wrong = serde_json::to_vec(&wrong).unwrap();
            assert!(
                aeneas_click::prepare(&wrong, &trusted, files, dispatch, &apply, &removal).is_err()
            );
            assert!(
                aeneas_click::prepare(&wrong, &wrong, files, dispatch, &apply, &removal).is_err()
            );
            let click =
                aeneas_click::prepare(&click, &trusted, files, dispatch, &apply, &removal).unwrap();
            let before = registry.program.functions.len();
            let capabilities = registry.capabilities.len();
            let matches = registry.declarations["TodoMvcModel.matches"];
            let target = registry.declarations["TodoMvcModel.target_id"];
            registry
                .declarations
                .insert("TodoMvcModel.matches".into(), target);
            assert!(
                click
                    .append_with_live_apply(&mut registry, &live_apply, &removal, files)
                    .is_err()
            );
            assert_eq!(registry.program.functions.len(), before);
            assert_eq!(registry.capabilities.len(), capabilities);
            registry
                .declarations
                .insert("TodoMvcModel.matches".into(), matches);
            // The selector helper identities already checked into this registry
            // must not be silently overwritten by a second source enrollment.
            let changes = input("AENEAS_CHANGE_HELPERS_IR");
            let change_trusted = input("AENEAS_CHANGE_HELPERS_TRUSTED");
            assert!(
                live_apply
                    .append_change(
                        change,
                        Replay {
                            witness: &changes,
                            trusted: &change_trusted
                        },
                        files,
                        &mut registry
                    )
                    .is_err()
            );
            assert_eq!(registry.declarations["TodoMvcModel.matches"], matches);
            assert_eq!(registry.declarations["TodoMvcModel.target_id"], target);
            let clicked = click
                .append_with_live_apply(&mut registry, &live_apply, &removal, files)
                .unwrap();
            let functions = [
                submit.function,
                linked_change.arm.function,
                clicked.function,
            ];
            println!(
                "Submit {}, Change {}, Click {}, borrowed Apply {}",
                functions[0].0, functions[1].0, functions[2].0, live_apply.function.0
            );
            let mut arms = vec![submit, linked_change.arm, clicked];
            let mut exports = vec![
                ("checked_submit", functions[0]),
                ("checked_change", functions[1]),
                ("checked_click", functions[2]),
            ];
            if include_hash {
                let role = input("AENEAS_COMBINED_HASH_WITNESS");
                let trusted = input("AENEAS_COMBINED_HASH_TRUSTED");
                let mut wrong: Value = serde_json::from_slice(&role).unwrap();
                wrong["labels"][0] = wrong["labels"][1].clone();
                let wrong = serde_json::to_vec(&wrong).unwrap();
                assert!(
                    aeneas_hash_change::prepare(&wrong, &trusted, files, dispatch, &apply).is_err()
                );
                assert!(
                    aeneas_hash_change::prepare(&wrong, &wrong, files, dispatch, &apply).is_err()
                );
                let hash =
                    aeneas_hash_change::prepare(&role, &trusted, files, dispatch, &apply).unwrap();
                let original = registry.declarations.remove(hash_roots[0]).unwrap();
                let before = registry.program.functions.len();
                let capabilities = registry.capabilities.len();
                assert!(
                    hash.append_with_live_apply(&mut registry, &live_apply, files)
                        .is_err()
                );
                assert_eq!(registry.program.functions.len(), before);
                assert_eq!(registry.capabilities.len(), capabilities);
                registry
                    .declarations
                    .insert(hash_roots[0].to_owned(), original);
                let hash = hash
                    .append_with_live_apply(&mut registry, &live_apply, files)
                    .unwrap();
                println!(
                    "HashChange {}, hash helper {}, text_eq helper {}",
                    hash.function.0,
                    registry.declarations[hash_roots[0]].0,
                    registry.declarations[hash_roots[1]].0
                );
                exports.push(("checked_hash_change", hash.function));
                arms.push(hash);
            }
            if matches!(checkpoint, Checkpoint::DoubleClick) {
                let unit = input("AENEAS_COMBINED_DOUBLE_PRIVATE");
                let body = input("AENEAS_COMBINED_DOUBLE_BODY");
                let trusted_unit = Replay {
                    witness: &unit,
                    trusted: &unit,
                };
                let trusted_body = Replay {
                    witness: &body,
                    trusted: &body,
                };
                let before = registry.program.functions.len();
                for selector_only in [true, false] {
                    let mut changed: Value = serde_json::from_slice(&body).unwrap();
                    if selector_only {
                        changed[2][2][1][1][0] = json!(35);
                    } else {
                        changed[3][2][3][2][2][1][1] = json!(true);
                    }
                    let encoded = serde_json::to_vec(&changed).unwrap();
                    let mut altered: Value = serde_json::from_slice(&unit).unwrap();
                    altered["private_aeneas_result"]["functions"][0]["body"] = changed;
                    let altered = serde_json::to_vec(&altered).unwrap();
                    assert!(
                        aeneas_double_click::append(
                            dispatch,
                            Replay {
                                witness: &altered,
                                trusted: &altered
                            },
                            Replay {
                                witness: &encoded,
                                trusted: &encoded
                            },
                            &live_apply,
                            files,
                            &mut registry
                        )
                        .is_err()
                    );
                }
                assert_eq!(registry.program.functions.len(), before);
                let double = aeneas_double_click::append(
                    dispatch,
                    trusted_unit,
                    trusted_body,
                    &live_apply,
                    files,
                    &mut registry,
                )
                .unwrap();
                println!("DoubleClick {}", double.function.0);
                exports.push(("checked_double_click", double.function));
                arms.push(double);
            }
            assert_dispatch_controls(dispatch, &mut registry, &arms);
            emit_arm_probes(
                registry,
                &exports,
                linked_change.event_constructor,
                live_apply.layout.app,
                "checked-combined",
                PathBuf::from(env::var_os("AENEAS_COMBINED_OUTPUT").unwrap()),
            );
        },
    );
}
