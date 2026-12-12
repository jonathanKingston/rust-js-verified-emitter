//! Shared typed LLBC decoder and experimental scalar frontend.
#[cfg(test)]
extern crate self as llbc_emit_js;
pub mod aeneas_apply;
pub mod aeneas_change_apply;
pub mod aeneas_change_set_all;
pub mod aeneas_click;
pub mod aeneas_core;
pub mod aeneas_double_click;
pub mod aeneas_drain;
pub mod aeneas_event_prefix;
mod aeneas_finish_keyboard;
pub mod aeneas_hash_change;
pub mod aeneas_indexed_removal;
pub mod aeneas_mount_caller;
pub mod aeneas_mount_listeners;
pub mod aeneas_on_event;
pub mod aeneas_restore_prefix;
pub mod aeneas_set_all;
pub mod aeneas_submit;
pub mod aeneas_title_edit;
pub mod compilation;
pub mod llbc;
#[allow(dead_code)] // Source evidence only until shared callback integration.
pub(crate) mod llbc_callback_targets;
pub mod llbc_host_capabilities;
pub mod option_bindings;
pub mod scalar_core;

mod external_core;
mod llbc_unit;
mod wire_targets;

pub mod declarations;

/// Checked source storage planning; source admission requires its checked per-function plan.
pub mod llbc_storage_plan;
