# Opt-in named host callbacks

The two `host_callbacks-{false,true}` requests use a state constructor, a
handle projection and Rust function pointers. The previous DOM route refuses
the original constructor and expects a different event and handle ABI. The
ordinary driver, the standard shared adapter, and the DOM route keep their
behavior. Only the standalone shared executable and the direct unit command
accept this new mode.

## Reproduce

From the repository root with the pinned Rust toolchain, wasm32 target,
Charon bundle, Lean toolchain, Python 3.9+, Git history, locked offline Cargo
dependencies and Node development dependencies installed, run the following
on a 64-bit host. Use a private Cargo target and a new evidence directory.

```sh
bash tools/cli_equivalence/callbacks/run.sh "$BUNDLE" "$TARGET" "$RUN"
```

The runner archives `3769bd9cf01e5d05ab036a0cef144ded7c1ea92b`, checks
the original Rust inputs against it, and runs that production emitter on the
same LLBC and binding bytes as the candidate. It checks the original Python
verifier and reuses its JS assertions against each original-program output.
See `$RUN/audit/report.json`, `$RUN/audit/contracts.mts` and
`$RUN/order.log`. To rerun only the comparisons on these builds, use a fresh
destination.

```sh
node tools/cli_equivalence/callbacks/check.mjs "$RUN" "$RUN/profiles" "$NEW_AUDIT"
```

For a standalone invocation after the run, use the unchanged request and
pass the reviewed policy separately. Choose an empty output directory and
provide the host implementation at `./host-callbacks-platform.mjs` beside
the emitted module before loading it.

```sh
policy=emitter/NAMED-CALLBACK-HOSTS.json
input="$RUN/inputs/host_callbacks-host.llbc"
request="$RUN/audit/host_callbacks-host-true/bindings.json"
"$RUN/profiles/package/llbc-emit-js-shared" "$input" "$DIST/app.mjs" "$request" \
  --host-bindings "$policy" --named-callbacks
"$RUN/profiles/control/scalar-unit-emit" llbc "$input" "$RUN/audit/manifest.json" \
  "$DIST/unit.mjs" --host-bindings "$policy" --named-callbacks
```

Use `host_callbacks-host-false` and `profiles/strict` for the other request.
The new switch is deliberately outside the previous help and usage contracts.

## Admission and behavior

* The policy is a byte-pinned projection of the existing callback authority.
  Approval binds the state root, both imports and both host signatures. The
  packaged CLI checks the independent request against that table. Changing
  the request or supplying a matching replacement policy grants no permission.
  The direct unit command receives a root manifest and the same explicit
  policy. Both require both public roots and refuse extra or missing roots.
* The resolver joins nominal types, binder regions, item IDs, reifications
  and single-use pointer transfers from the original declarations. The body
  witness consumes the constructor, loans, calls, conditional drops, cleanup,
  accessor and private handlers. It admits a fresh record of constant u32s
  and a trailing vector of one-word handles. A named handler increments one
  word with checked arithmetic and may then store the event word. Registration
  is direct or through a single checked forwarding helper. Capturing closures,
  arbitrary function pointers, other bodies and unapproved hosts stay outside
  this route.
* Core checks and lowers the private u32 addition. The shared backend uses
  typed module builders for registration, guards and live writes. It retains
  one function identity per source target, accepts the host-supplied state on
  each call, and preserves the relative order of vector capture and host call.
  A trusted host must honor its declared result type. Returned handles are
  stored by identity without eager getter reads. Projection and dispatch
  validate them when used. No privileged host module is bundled.
* The shared module embeds arithmetic. Its JS and declaration spelling differ
  from the old printer. The audit requires exact JS and declaration bytes
  between direct and packaged outputs, matching host imports and public names,
  and strict TypeScript compatibility in both directions with the reference.
  Late invalid u32 observations and invalid array lengths are rejected without
  coercion, even where legacy accessors could return a non-integer. A failure
  after the first successful setter preserves that write.

## Evidence and integration

The focused audit exercises both original profiles at 32 and 64 bits, plus
an independent host-width application with timer-first registration and a
repeated event target. It compares 64 native steps, checks aliases, reentry,
overflow and exception order, and exercises 96 controls including 27 LLBC
mutations on each entry point. Each refusal requires a normal exit with the
expected diagnostic and no new artifacts. Collision tests preserve existing
files. The executable comparisons run with an empty PATH.

`CallbackOrder.lean` proves equality of two post-guard arithmetic schedules,
overflow before any write, and a late event failure after a committed write.
It also proves that appending successful handles preserves order, including
host state on the first failure. Negative checks require the corresponding
proofs to fail when the event observes the old state or handles are prepended.
The proof assumes the modeled effects. LLBC
extraction, borrow and target validation, host behavior, JS generation and
execution, and the emitted bytes remain outside this proof.

For the joined audit, replace only the two positive callback rows in
`tools/cli_equivalence/matrix.mjs` with the explicit policy and switch above.
Remove their positive gap and refusal expectations. Preserve the existing
invalid requests and unflagged, wire and DOM refusal checks. Copy the checked
`host-callbacks-platform.mjs` from `strict/legacy` into the shared dist as
well as the reference dist in `check.mjs`. Keep the scalar sidecar on the
reference side. The direct check already forwards the flags. Review the
resulting two additional valid pairs and two embedded runtimes together with
the other integration changes. This companion changes no joined counts,
default policy, CI jobs, compiler-wide proofs, or browser gates.
