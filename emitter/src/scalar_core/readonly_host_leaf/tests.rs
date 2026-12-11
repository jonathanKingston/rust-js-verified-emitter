use super::*;
use llbc_emit_js::llbc_host_capabilities;
use std::{fs, path::Path};

fn read(path: impl AsRef<Path>) -> Value {
    serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
}

const TEST_BINDINGS: &[u8] = br#"{
    "imports": {
        "emit_notice": ["./fixture-host.mjs", "emit_notice"],
        "attach_topic": ["./fixture-host.mjs", "attach_topic"]
    },
    "host_signatures": {
        "emit_notice": [["u32"], "unit"],
        "attach_topic": [["u32", "text", "u32"], "u32"]
    }
}"#;

fn named<'a>(source: &'a l::Source, name: &str) -> &'a l::Declaration {
    source
        .translated
        .fun_decls
        .iter()
        .flatten()
        .find(|decl| decl.item_meta.name.last().and_then(l::PathPart::ident) == Some(name))
        .unwrap()
}

fn witness(input: &Value, bindings: &[u8], name: &str) -> Result<Leaf> {
    let source: l::Source =
        serde_json::from_value(input.clone()).map_err(|error| error.to_string())?;
    // The legacy binary compiles its own decoder. Resolve the very same
    // input through the library's authorized-capability resolver in both.
    let host_source = serde_json::from_value(input.clone()).map_err(|error| error.to_string())?;
    let records = RecordContext {
        host_regions: llbc_host_capabilities::resolve(&host_source, bindings)?
            .iter()
            .map(|capability| (capability.declaration, capability.readonly_regions))
            .collect(),
        ..RecordContext::default()
    };
    check(&source, named(&source, name), &records)
}

#[test]
#[ignore = "requires the exact retained unchanged TodoMVC LLBC and approved host table"]
fn actual_readonly_element_receiver_leaves() {
    let input = read(std::env::var_os("LLBC_READONLY_LEAF_ACTUAL").unwrap());
    let bindings = fs::read(std::env::var_os("LLBC_READONLY_LEAF_BINDINGS").unwrap()).unwrap();
    assert_eq!(
        witness(&input, &bindings, "focus").unwrap(),
        Leaf {
            receiver: 6,
            host: 46,
            arguments: vec![Input::ReceiverField(0)],
            result: Output::Unit,
        }
    );
    assert_eq!(
        witness(&input, &bindings, "listen").unwrap(),
        Leaf {
            receiver: 6,
            host: 51,
            arguments: vec![
                Input::ReceiverField(0),
                Input::Argument(1),
                Input::Argument(2)
            ],
            result: Output::Record(8),
        }
    );
}

fn method<'a>(input: &'a mut Value, name: &str) -> &'a mut Value {
    input["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|decl| {
            decl["item_meta"]["name"]
                .as_array()
                .and_then(|p| p.last())
                .is_some_and(|part| part["Ident"][0] == name)
        })
        .unwrap()
}

fn refuses(base: &Value, name: &str, reason: &str, edit: impl FnOnce(&mut Value)) {
    let mut changed = base.clone();
    edit(method(&mut changed, name));
    assert_eq!(witness(&changed, TEST_BINDINGS, name).unwrap_err(), reason);
}

#[test]
#[ignore = "requires freshly pinned Charon source for the Rust fixture"]
fn fresh_readonly_leaf_identity_and_nonescape() {
    let stage = std::path::PathBuf::from(std::env::var_os("LLBC_READONLY_LEAF_FIXTURE").unwrap());
    for target in ["host", "wasm32"] {
        let input = read(stage.join(format!("{target}.llbc")));
        let source: l::Source = serde_json::from_value(input.clone()).unwrap();
        let notified = witness(&input, TEST_BINDINGS, "notify").unwrap();
        let subscribed = witness(&input, TEST_BINDINGS, "subscribe").unwrap();
        assert_eq!(notified.host, named(&source, "emit_notice").def_id);
        assert_eq!(notified.arguments, [Input::ReceiverField(1)]);
        assert_eq!(notified.result, Output::Unit);
        assert_eq!(subscribed.receiver, notified.receiver);
        assert_eq!(subscribed.host, named(&source, "attach_topic").def_id);
        assert_eq!(
            subscribed.arguments,
            [
                Input::ReceiverField(1),
                Input::Argument(1),
                Input::Argument(2)
            ]
        );
        assert!(matches!(subscribed.result, Output::Record(_)));
        for name in ["escape", "duplicate", "writable"] {
            assert!(witness(&input, TEST_BINDINGS, name).is_err(), "{name}");
        }
        let mut wrong_nominal = input.clone();
        let receiver = wrong_nominal["translated"]["type_decls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|decl| decl["def_id"] == notified.receiver)
            .unwrap();
        receiver["kind"]["Struct"][1]["ty"] = json!({"Untagged":{"Scalar":"Bool"}});
        assert_eq!(
            witness(&wrong_nominal, TEST_BINDINGS, "notify").unwrap_err(),
            "readonly leaf requires a closed u32-field product"
        );

        let field =
            "/body/Structured/body/statements/3/kind/Assign/1/Use/0/Copy/0/kind/Projection/1/Field";
        let raw_copy = "/body/Structured/body/statements/3/kind/Assign/1/Use/0/Copy/1";
        let host = "/body/Structured/body/statements/8/kind/Call";
        let reborrow = "/body/Structured/body/statements/5/kind/Assign/1/Ref";
        let mut wrong_impl = input.clone();
        let implementation_id = method(&mut wrong_impl, "notify").pointer(raw_copy).unwrap()
            ["Untagged"]["kind"]["TraitImpl"]["id"].as_u64().unwrap();
        let implementation = wrong_impl["translated"]["trait_impls"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|entry| entry["def_id"] == implementation_id)
            .unwrap();
        implementation["is_unsafe"] = json!(true);
        assert_eq!(
            witness(&wrong_impl, TEST_BINDINGS, "notify").unwrap_err(),
            "readonly leaf requires exact primitive u32 Copy provenance"
        );

        let host_call = |d: &mut Value, tail: &str, replacement: Value| {
            *d.pointer_mut(&format!("{host}{tail}")).unwrap() = replacement;
        };
        refuses(
            &input,
            "notify",
            "readonly leaf receiver field identity/type mismatch",
            |d| {
                d.pointer_mut(field).unwrap()[1] = json!(99);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires a field, value argument, or exact string reborrow",
            |d| {
                d.pointer_mut(field).unwrap()[0] = json!(0);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires exact primitive u32 Copy operand",
            |d| {
                d.pointer_mut(raw_copy).unwrap()["Untagged"]["kind"]["TraitImpl"]["id"] =
                    json!(999);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires exact late-bound shared regions",
            |d| {
                d["generics"]["regions"][0]["late_bound"] = json!(false);
            },
        );
        refuses(
            &input,
            "notify",
            "readonly leaf requires the original inherent receiver declaration",
            |d| {
                d["src"] = json!("Normal");
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf source argument or region mismatch",
            |d| {
                let locals = d["body"]["Structured"]["locals"]["locals"]
                    .as_array_mut()
                    .unwrap();
                assert_eq!(locals[2]["index"], 2);
                locals.remove(2);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf body local or region mismatch",
            |d| {
                d["body"]["Structured"]["locals"]["locals"][2]["ty"]["Untagged"]["Ref"][0] =
                    json!({"Body":7000});
            },
        );
        refuses(
            &input,
            "subscribe",
            "string reborrow pointer metadata base/type mismatch",
            |d| {
                d.pointer_mut(reborrow).unwrap()["ptr_metadata"]["Read"]["kind"]["Projection"][0]
                    ["kind"]["Local"] = json!(1);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf string reborrow changes argument identity or region",
            |d| {
                d.pointer_mut(reborrow).unwrap()["ptr_metadata"]["Read"]["kind"]["Projection"][0]
                    ["ty"]["Untagged"]["Ref"][0] = json!({"Body":0});
            },
        );
        refuses(&input, "subscribe", "host call region out of scope", |d| {
            host_call(
                d,
                "/call/func/Regular/generics/regions/0",
                json!({"Body":7000}),
            );
        });
        refuses(
            &input,
            "subscribe",
            "readonly leaf requires an approved host declaration",
            |d| {
                host_call(d, "/call/func/Regular/kind/Fun", json!(7000));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf host unwind must retire only the original arguments in order",
            |d| {
                host_call(d, "/on_unwind/statements/0/kind/StorageDead", json!(1));
            },
        );
        refuses(
            &input,
            "subscribe",
            "scalar Core refuses call unwind effects",
            |d| {
                host_call(d, "/on_unwind/statements/0/kind", json!("Return"));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf place identity/type mismatch",
            |d| {
                host_call(d, "/call/args/2/Move/kind/Local", json!(3));
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf result must construct the declared owned host result",
            |d| {
                d["body"]["Structured"]["body"]["statements"][12]["kind"]["Assign"][1]["Aggregate"]
                    [1] = json!([]);
            },
        );
        refuses(
            &input,
            "subscribe",
            "readonly leaf result or argument scope escapes",
            |d| {
                let statements = d["body"]["Structured"]["body"]["statements"]
                    .as_array_mut()
                    .unwrap();
                let mut extra = statements[15].clone();
                extra["id"] = json!(7000);
                statements.insert(15, extra);
            },
        );
    }
}
