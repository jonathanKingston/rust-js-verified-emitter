//! Shared typed LLBC decoder and experimental scalar frontend.
pub mod aeneas_core;
pub mod compilation;
pub mod llbc;
pub mod scalar_core;

mod llbc_unit;

pub mod declarations;

/// Read-only structural planning; never invokes compiler admission or emission.
pub mod llbc_storage_plan;
