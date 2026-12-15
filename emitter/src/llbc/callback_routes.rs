//! Normalized named-item transfers. Only the shared source resolver
//! constructs these routes from the original LLBC and authorized hosts.
use super::Id;

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Callbacks {
    pub state_export: Id,
    pub state_type: Id,
    /// In source order, retaining repeated registrations.
    pub sites: Vec<Site>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Site {
    pub target: Id,
    pub host: Id,
    /// From the cast in the state export through the final authorized call.
    pub transfers: Vec<Transfer>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Transfer {
    pub caller: Id,
    /// Zero-based top-level statement position. The call immediately follows.
    pub assignment: usize,
    /// None for the cast, otherwise the exact formal local copied here.
    pub input: Option<Id>,
    pub temporary: Id,
    pub callee: Id,
    /// Zero-based argument at the receiving call.
    pub argument: usize,
    pub destination: Id,
}
