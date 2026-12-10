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

Focused acceptance on compiler checkpoint `2e1afbd` passed 77 emitter tests
and separate fresh 2,560-case host64 and 2,560-case genuine Rust-Wasm32 cohorts.
A test-only lint fix produced `4e38f44`; all compiler bytes were unchanged and
strict all-target Clippy passed. Fifty-six live/dead synthetic mutations of fresh
extractions refused with exact normal exit1 and no paired output artifacts;
eight prior output profiles stayed byte-identical. A direct legacy public-byte
comparison refused its existing unsupported owned-value ABI; a separately
attributed public-U32/private-byte Rust bridge checked 256 values per extracted
profile against native/shared/current legacy JS. Those focused receipts remain
separate from historical61 cohorts and from the new durable-controller checks.

The new mandatory `verify_llbc_u8_switches.mjs` stage extracts the durable tools
fixture separately for genuine host64/Wasm32, compares independent native/Wasm,
Core and generated Node results, checks TypeScript, retains the old public-byte
ABI refusal and runs the separate legacy bridge. It runs after the existing
unsigned stage without removing any old command. Its portable assertion adapter
also drives one correctness browser document. Generated modules remain outside
dist. Fresh run directories preserve failed attempts; only a complete profile
pair publishes canonical fixtures, and the completed report is written last.
This is not transactional I/O: the caller requires new completed report bytes,
current controller/imported-helper/input hashes and all four output hashes.
Missing pinned Wasm targets, resource/process failures or stale artifacts fail.
Raw per-command streams/inputs and tool/compiler hashes are retained. The consumed
`dist/scalar.mjs` produced by the preceding complete build is input-hash bound to
its copied bridge runtime. Native/Wasm outputs and the actual rustup-resolved
rustc executable are hashed; both byte and second-u32 step arguments receive
noncoercive boundary checks.

The durable controller subsequently passed a separate fresh acceptance at
`30b3fc9`: actual host64 and genuine Wasm32 source/native/Core/Oxc/TypeScript
checks and one fresh Chrome correctness document. The scanner integration tree
still needs its complete gate; this does not reattribute those older results. Its fixtures and
adapters are handwritten validation, never compiler output. No new theorem or
Rust-to-JavaScript preservation claim is made; actual frontend/TypeFact/native
JavaScript/Oxc bridges remain open. Equality/branch semantics reuse existing Core
contracts. Final publication-prefix integration and authoritative CI are pending.
