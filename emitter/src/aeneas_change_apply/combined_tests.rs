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

pub(crate) fn with_event_replays(
    run: impl FnOnce(
        &CheckedChangeSetAll<'_>,
        SourceFiles<'_>,
        crate::aeneas_on_event::EventReplays<'_>,
    ),
) {
    use crate::aeneas_on_event::EventReplays;

    fn replay((witness, trusted): &(Vec<u8>, Vec<u8>)) -> Replay<'_> {
        Replay { witness, trusted }
    }

    with_change(|change, files| {
        let named = |path, trusted| (input(path), input(trusted));
        let retained = |path| named(path, path);
        let change_apply = retained("AENEAS_CHANGE_APPLY_WITNESS");
        let change_helpers = named("AENEAS_CHANGE_HELPERS_IR", "AENEAS_CHANGE_HELPERS_TRUSTED");
        let apply = retained("AENEAS_LIVE_APPLY_WITNESS");
        let submit = named("AENEAS_SUBMIT_ROLE", "AENEAS_SUBMIT_ROLE_TRUSTED");
        let submit_hosts = named("AENEAS_SUBMIT_HOSTS", "AENEAS_SUBMIT_HOSTS_TRUSTED");
        let click = named(
            "AENEAS_COMBINED_CLICK_WITNESS",
            "AENEAS_COMBINED_CLICK_TRUSTED",
        );
        let removal = retained("AENEAS_COMBINED_REMOVAL_WITNESS");
        let double = retained("AENEAS_COMBINED_DOUBLE_PRIVATE");
        let double_body = retained("AENEAS_COMBINED_DOUBLE_BODY");
        let finish = named(
            "AENEAS_COMBINED_FINISH_WITNESS",
            "AENEAS_COMBINED_FINISH_TRUSTED",
        );
        let hosts = named(
            "AENEAS_COMBINED_KEYDOWN_HOSTS",
            "AENEAS_COMBINED_KEYDOWN_HOSTS_TRUSTED",
        );
        let title = retained("AENEAS_COMBINED_TITLE_WITNESS");
        let hash = named(
            "AENEAS_COMBINED_HASH_WITNESS",
            "AENEAS_COMBINED_HASH_TRUSTED",
        );
        let roles = EventReplays {
            change_apply: replay(&change_apply),
            change_helpers: replay(&change_helpers),
            apply: replay(&apply),
            submit: replay(&submit),
            submit_hosts: replay(&submit_hosts),
            click: replay(&click),
            removal: replay(&removal),
            double_click: replay(&double),
            double_click_body: replay(&double_body),
            finish_keyboard: replay(&finish),
            keydown_hosts: replay(&hosts),
            title_edit: replay(&title),
            hash_change: replay(&hash),
        };
        run(change, files, roles);
    });
}

#[test]
#[ignore = "requires all original Lean event roles and the checked ordinary app registry"]
fn unchanged_on_event_exports_all_seven_checked_arms() {
    use crate::aeneas_on_event::{EventReplays, append};

    fn reject(
        change: &CheckedChangeSetAll<'_>,
        registry: &mut Registry<'_>,
        replay: EventReplays<'_>,
        files: SourceFiles<'_>,
    ) {
        let snapshot = |registry: &Registry<'_>| {
            (
                registry.program.functions.len(),
                registry.capabilities.len(),
                registry.targets.imports.len(),
                format!("{:?}", registry.targets.external),
                registry.declarations.clone(),
            )
        };
        let before = snapshot(registry);
        assert!(append(change, replay, files, registry).is_err());
        assert_eq!(snapshot(registry), before);
    }

    let roots = ["TodoMvcModel.js_dom.hash", "TodoMvcModel.js_dom.text_eq"];
    with_event_replays(|change, files, roles| {
        with_mounted_registry(files, &roots, |mut registry| {
            let mut stale = files;
            stale.lean_object = b"stale Lean object";
            reject(change, &mut registry, roles, stale);
            for (field, value) in [
                ("saveOnFocusOut", json!(false)),
                ("editSelector", json!(".toggle")),
                ("keys", json!(["Escape", "Enter"])),
                ("focusTag", json!(5)),
                ("edit", json!("TodoMvcModel.todo.remove")),
                ("apply", json!("TodoMvcModel.save")),
                ("closest", json!("TodoMvcModel.matches")),
            ] {
                let mut forged: Value =
                    serde_json::from_slice(roles.finish_keyboard.witness).unwrap();
                forged["role"][field] = value;
                let forged = serde_json::to_vec(&forged).unwrap();
                reject(
                    change,
                    &mut registry,
                    EventReplays {
                        finish_keyboard: Replay {
                            witness: &forged,
                            trusted: roles.finish_keyboard.trusted,
                        },
                        ..roles
                    },
                    files,
                );
                reject(
                    change,
                    &mut registry,
                    EventReplays {
                        finish_keyboard: Replay {
                            witness: &forged,
                            trusted: &forged,
                        },
                        ..roles
                    },
                    files,
                );
            }
            reject(
                change,
                &mut registry,
                EventReplays {
                    keydown_hosts: roles.submit_hosts,
                    ..roles
                },
                files,
            );
            let original_hash = registry.declarations.remove(roots[0]).unwrap();
            reject(change, &mut registry, roles, files);
            registry
                .declarations
                .insert(roots[0].to_owned(), original_hash);

            let owned = registry.declarations["TodoMvcModel.apply"];
            let start = registry.program.functions.len();
            let root = append(change, roles, files, &mut registry).unwrap();
            assert_eq!(registry.declarations["TodoMvcModel.apply"], owned);
            assert_eq!(registry.declarations["TodoMvcModel.on_event"], root);
            assert!(root.0 > start);
            reject(change, &mut registry, roles, files);
            let abi = registry.targets.external.clone().unwrap();
            assert_eq!(abi.roots, [root]);
            println!(
                "on_event Core root {}, owned Apply {}, base functions {}",
                root.0, owned.0, start
            );
            println!(
                "Checked dispatch tags {:?}",
                change
                    .checked_dispatch()
                    .arms()
                    .iter()
                    .map(|arm| arm.tag)
                    .collect::<Vec<_>>()
            );
            let unit = c::CompilationUnit::validate_with_external_hosts(
                registry.program.functions,
                vec![c::Export {
                    name: "on_event".into(),
                    function: root,
                }],
                registry.profile,
                registry.program.records,
                registry.program.enums,
                registry.capabilities,
                abi,
            )
            .unwrap();
            let js = emit(&unit, &registry.targets);
            let declarations = crate::declarations::emit(&unit).unwrap();
            let output = PathBuf::from(env::var_os("AENEAS_COMBINED_OUTPUT").unwrap());
            fs::write(output.join("on_event.mjs"), js).unwrap();
            fs::write(output.join("on_event.d.mts"), declarations).unwrap();
        });
    });
}
