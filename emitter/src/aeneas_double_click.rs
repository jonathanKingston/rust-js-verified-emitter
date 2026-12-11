//! Link the retained exact begin_edit equation to the live Aeneas registry.
use crate::{
    aeneas_change_apply::RegistryApply,
    aeneas_change_set_all::Replay,
    aeneas_core::{SourceArtifacts, source_profile},
    aeneas_drain::SourceFiles,
    aeneas_event_prefix::{BoundArm, CheckedDispatch, Role},
    compilation::aeneas_live::Registry,
};
use serde_json::{Value, json};

pub(crate) const EDIT: &str = "TodoMvcModel.begin_edit";
pub(crate) const MATCHES: &str = "TodoMvcModel.matches";
pub(crate) const TARGET: &str = "TodoMvcModel.target_id";
pub(crate) const APPLY: &str = "TodoMvcModel.apply";
const SOURCE: &str = "Aeneas DoubleClick differs from the original checked begin_edit source";

pub fn append<'a>(
    dispatch: &'a CheckedDispatch,
    original: Replay<'_>,
    exact_body: Replay<'_>,
    apply: &RegistryApply,
    files: SourceFiles<'_>,
    registry: &mut Registry<'_>,
) -> Result<BoundArm<'a>, String> {
    if original.witness != original.trusted || exact_body.witness != exact_body.trusted {
        return Err(SOURCE.into());
    }
    let arm = dispatch
        .arms()
        .iter()
        .find(|arm| matches!(&arm.role, Role::Direct { callee, literal: None } if callee == EDIT))
        .ok_or(SOURCE)?;
    let package: Value =
        serde_json::from_slice(original.witness).map_err(|error| error.to_string())?;
    let doc = &package["private_aeneas_result"];
    let body: Value =
        serde_json::from_slice(exact_body.witness).map_err(|error| error.to_string())?;
    let context = SourceArtifacts {
        module_name: "TodoDomLinked".into(),
        llbc: std::str::from_utf8(files.llbc)
            .map_err(|error| error.to_string())?
            .into(),
        lean_module: std::str::from_utf8(files.lean)
            .map_err(|error| error.to_string())?
            .into(),
    };
    let bytes = serde_json::to_vec(doc).map_err(|error| error.to_string())?;
    if source_profile(&bytes, Some(&context))? != registry.profile {
        return Err(SOURCE.into());
    }
    let function = crate::llbc_unit::append_double_click(
        dispatch.source_id(files)?,
        arm.tag,
        doc,
        &body,
        apply,
        files,
        registry,
    )?;
    Ok(BoundArm {
        source: arm,
        function,
    })
}

pub(crate) fn exact_edit_schedule(
    body: &Value,
    app: usize,
    model: usize,
    listeners: usize,
    selector: &str,
) -> bool {
    let event = json!(["param", 1]);
    let original = json!(["param", 0]);
    let updated = json!([
        "record",
        app,
        [
            ["field", app, model, original],
            ["local", 1],
            ["field", app, listeners, original]
        ]
    ]);
    *body
        == json!([
            "bind",
            "bool",
            [
                "call",
                MATCHES,
                [event, ["str_literal", selector.as_bytes()]]
            ],
            [
                "branch",
                ["local", 0],
                [
                    "bind",
                    "optional_u32",
                    ["call", TARGET, [event]],
                    [
                        "bind",
                        "unit",
                        ["call", APPLY, [updated, ["boolean", false]]],
                        ["ret", updated]
                    ]
                ],
                ["ret", original]
            ]
        ])
}
