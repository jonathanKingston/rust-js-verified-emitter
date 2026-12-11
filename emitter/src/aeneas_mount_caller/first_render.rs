use super::Artifacts;
use crate::aeneas_drain;
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "camelCase")]
pub(super) struct FirstRender {
    format: String,
    artifacts: Artifacts,
    mount: String,
    render: String,
    first_view: String,
    pub(super) route_hosts: Vec<String>,
    pub(super) install_hosts: Vec<String>,
    save: bool,
}

impl FirstRender {
    pub(super) fn from_replay(
        bytes: &[u8],
        trusted: &[u8],
        files: aeneas_drain::SourceFiles<'_>,
        mount: &str,
    ) -> Result<Self, String> {
        if bytes != trusted {
            return Err("first render requires its exact source witness bytes".into());
        }
        let witness: Self = serde_json::from_slice(bytes).map_err(|err| err.to_string())?;
        if witness.format != "aeneas-owned-first-render-v1"
            || !witness.artifacts.matches(files)
            || witness.mount != mount
            || witness.render != "TodoMvcModel.view.render"
            || witness.first_view != "TodoMvcModel.todo.view"
            || witness.save
            || witness.route_hosts != ["dom_hash", "dom_text_eq"]
            || witness.install_hosts != ["dom_query", "dom_html"]
        {
            return Err("first render differs from the owned source premise".into());
        }
        Ok(witness)
    }
}
