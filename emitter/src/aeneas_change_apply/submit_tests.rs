use super::*;
use crate::{aeneas_event_prefix::BoundArm, aeneas_submit};

#[test]
#[ignore = "requires the pinned mount, Change, Submit and live Apply Aeneas artifacts"]
fn original_submit_joins_the_change_registry() {
    with_mounted_change(|change, files, mut registry| {
        let change_role = input("AENEAS_CHANGE_APPLY_WITNESS");
        let apply_role = input("AENEAS_LIVE_APPLY_WITNESS");
        let apply = append_registry(
            Replay {
                witness: &change_role,
                trusted: &change_role,
            },
            Replay {
                witness: &apply_role,
                trusted: &apply_role,
            },
            change,
            files,
            &mut registry,
        )
        .unwrap();
        let change_bytes = input("AENEAS_CHANGE_HELPERS_IR");
        let change_trusted = input("AENEAS_CHANGE_HELPERS_TRUSTED");
        let linked_change = apply
            .append_change(
                change,
                Replay {
                    witness: &change_bytes,
                    trusted: &change_trusted,
                },
                files,
                &mut registry,
            )
            .unwrap();
        let dispatch = change.checked_dispatch();
        let role = input("AENEAS_SUBMIT_ROLE");
        let role_trusted = input("AENEAS_SUBMIT_ROLE_TRUSTED");
        let hosts = input("AENEAS_SUBMIT_HOSTS");
        let hosts_trusted = input("AENEAS_SUBMIT_HOSTS_TRUSTED");
        let role_replay = Replay {
            witness: &role,
            trusted: &role_trusted,
        };
        let host_replay = Replay {
            witness: &hosts,
            trusted: &hosts_trusted,
        };
        let original: Value = serde_json::from_slice(&role).unwrap();
        let before_functions = registry.program.functions.len();
        let before_caps = registry.capabilities.len();
        let before_imports = registry.targets.imports.len();
        for (field, value) in [
            ("selector", json!([46, 116, 111, 103, 103, 108, 101])),
            ("model", json!("TodoMvcModel.todo.Task")),
            ("append", json!("TodoMvcModel.todo.set_all")),
            ("required", json!("TodoMvcModel.js_dom.query")),
            ("value", json!("TodoMvcModel.js_dom.dom_key")),
            ("tag", json!(1)),
        ] {
            let mut changed = original.clone();
            changed["role"][field] = value;
            let changed = serde_json::to_vec(&changed).unwrap();
            for trusted in [role_trusted.as_slice(), changed.as_slice()] {
                assert!(
                    aeneas_submit::append(
                        dispatch,
                        Replay {
                            witness: &changed,
                            trusted
                        },
                        host_replay,
                        &apply,
                        files,
                        &mut registry
                    )
                    .is_err(),
                    "{field}"
                );
            }
        }
        let app = apply.layout.app;
        let field = apply.layout.model_field;
        let model_field = registry.program.records[app.0].fields[field].ty;
        registry.program.records[app.0].fields[field].ty =
            c::Type::Record(registry.record_ids["TodoMvcModel.todo.Task"]);
        assert!(
            aeneas_submit::append(
                dispatch,
                role_replay,
                host_replay,
                &apply,
                files,
                &mut registry
            )
            .is_err()
        );
        registry.program.records[app.0].fields[field].ty = model_field;
        let query = registry.declarations["TodoMvcModel.js_dom.query"];
        let original_query = registry.program.functions[query.0].clone();
        let c::Operation::Literal(c::Value::UInt { value, .. }) =
            &mut registry.program.functions[query.0].blocks[0].instructions[0].operation
        else {
            panic!("original zero query root")
        };
        *value = 1;
        assert!(
            aeneas_submit::append(
                dispatch,
                role_replay,
                host_replay,
                &apply,
                files,
                &mut registry
            )
            .is_err()
        );
        registry.program.functions[query.0] = original_query;
        let expected: Value = serde_json::from_slice(&hosts).unwrap();
        for (field, value) in [
            ("name", json!("TodoMvcModel.forged.dom_value")),
            ("result", json!("str")),
        ] {
            let mut changed = expected.clone();
            changed["hosts"][1][field] = value;
            let changed = serde_json::to_vec(&changed).unwrap();
            assert!(
                aeneas_submit::append(
                    dispatch,
                    role_replay,
                    Replay {
                        witness: &changed,
                        trusted: &changed
                    },
                    &apply,
                    files,
                    &mut registry
                )
                .is_err(),
                "{field}"
            );
        }
        let mut stale = files;
        stale.bindings = b"{}";
        assert!(
            aeneas_submit::append(
                dispatch,
                role_replay,
                host_replay,
                &apply,
                stale,
                &mut registry
            )
            .is_err()
        );
        assert_eq!(registry.program.functions.len(), before_functions);
        assert_eq!(registry.capabilities.len(), before_caps);
        assert_eq!(registry.targets.imports.len(), before_imports);

        let submitted = aeneas_submit::append(
            dispatch,
            role_replay,
            host_replay,
            &apply,
            files,
            &mut registry,
        )
        .unwrap();
        assert_eq!(submitted.source.tag, 0);
        let code = &registry.program.functions[submitted.function.0];
        let [head, success, _] = code.blocks.as_slice() else {
            panic!("original Submit shape")
        };
        let abi = registry.targets.external.as_ref().unwrap();
        let steps = |block: &c::Block| {
            block
                .instructions
                .iter()
                .filter_map(|instruction| match instruction.operation {
                    c::Operation::HostCall { capability, .. } => Some((
                        abi.effect(capability),
                        registry.capabilities[capability.0].name.as_str(),
                    )),
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let pre = steps(head);
        assert_eq!(pre.len(), 3);
        assert_eq!(pre[0], (None, "dom_prevent_default"));
        assert_eq!(pre[1], (None, "dom_value"));
        assert!(
            matches!(pre[2].0, Some(c::ExternalEffect::CaptureRecord { record, field: capture, .. }) if record == app && capture == field)
        );
        let post = steps(success);
        assert_eq!(post[0], (None, "dom_set_value"));
        assert!(
            matches!(post[1].0, Some(c::ExternalEffect::ShareRecord { record }) if record == app)
        );
        assert!(
            matches!(success.instructions.last().unwrap().operation, c::Operation::Call { function, .. } if function == apply.function)
        );
        let change_function = linked_change.arm.function;
        let next = dispatch
            .append_to(
                &mut registry,
                &[
                    BoundArm {
                        source: submitted.source,
                        function: submitted.function,
                    },
                    linked_change.arm,
                ],
            )
            .unwrap_err();
        assert_eq!(
            next,
            "Aeneas dispatch requires every independently checked live arm"
        );
        println!(
            "Submit {}, query {}, borrowed Apply {}, original Change {}. Public on_event refused: {next}",
            submitted.function.0,
            registry.declarations["TodoMvcModel.view.required"].0,
            apply.function.0,
            before_functions - 1
        );
        let output = PathBuf::from(env::var_os("AENEAS_SUBMIT_OUTPUT").unwrap());
        emit_arm_probes(
            registry,
            &[
                ("checked_change", change_function),
                ("checked_submit", submitted.function),
            ],
            linked_change.event_constructor,
            app,
            "checked-submit",
            output,
        );
    });
}
