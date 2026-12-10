# Typed U8 switches: parity preparation

This isolated change adds typed `u8` integer switches to the opt-in shared LLBC
frontend on frozen61 `d44c8fb`. It reuses existing Core `UInt::U8`, equality,
branches and backend representation. It changes neither Core nor the arithmetic
policy, pointer-target metadata, public ABI or scanner/array/slice admission.
The legacy compiler and Aeneas frontend are unchanged.

The single `SwitchPlan::validate` handles original-source preflight and both live
CPS and CFG paths. Unsigned plans carry the validated U8 or U32 kind. Tag width
and declared type must agree with the subject; U8 tags are decimal digits within
0..255. Duplicate values, missing fallback, invalid indices and unselected arms
refuse before CFG filtering, including unreachable source. Existing U32 parsing
and diagnostics are retained; the unsupported-subject diagnostic now lists U8.
Both lowerers create literals/comparisons with the validated kind. Grouped tags
share one arm; extra tests carry the already evaluated subject and local state.
No U8 arithmetic is admitted. Existing initialization checks still use fresh live
state, separate from the discarded type-only preflight environment.

Production control `ad0c844` already handles typed U8 value switches in
`emitter/src/emitter.rs` (integer-switch width selection/tag checks) and bounds U8
constants in its `constant` helper. The valid semantics intended here agree:
0/255 and grouped arms select their branch, all other byte values select the
required default. This statement is from source review, **not** a newly executed
production or native comparison.

`tests/llbc_u8_switches.rs` is synthetic LLBC coverage, derived explicitly from
the existing handbuilt U32 schema. Prepared tests cover both pointer profiles,
all 256 subjects, grouped/returning/default-only arms, valid dead-source byte
identity, malformed tag/range/type/branch metadata in live/dead and loop paths,
real loop local-state transfers and live initializedness. Existing invalid-U8
empty-return and unsupported-usize controls remain; the former fails because
its result is uninitialized. `tests/fixtures/u8-switch/source.rs` is a prepared
Rust extraction/native control, not an extracted artifact or measured output.

Only formatting/static scope checks have run on this preparation. Cargo,
extraction/native/Core/Node/TypeScript/browser and any model acceptance are
pending root review/lease. No new theorem or Rust-to-JavaScript preservation
claim is made; actual frontend/TypeFact/native JS/Oxc bridges remain open.
