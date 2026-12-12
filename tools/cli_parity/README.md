# Production CLI and package comparison

This is a separate, opt-in companion to [the #213 inventory](../verify_retirement.mjs).
The ordinary command is still `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json`.
It takes three positional paths. Production profiles, renames and selection
live in the JSON. The independent `scalar-unit-emit llbc` command uses an
explicit roots manifest followed by the output path and optional host flags.

## Run locally

Use a native 64-bit checkout with the project's pinned Rust, wasm32 target,
Charon bundle, Lean and Node. Have the locked Cargo caches, the Git commit in
`tools/fixtures/original-todo-revision` and the dependencies from
`npm ci --include=dev` available. Run from the repository root. Supply an
isolated Cargo directory and a new output directory, with its parent present.

```sh
node --test tools/cli_parity/checks.test.mjs
bash tools/cli_parity/run.sh "$AENEAS_DIR" "$ISOLATED_TARGET" "$NEW_RUN"
```

The second command includes the fast tests. It builds offline with one Cargo job,
extracts both real targets and both browser workspaces, regenerates checked
runtime inputs and writes `$NEW_RUN/audit/report.json` only after all checks
pass. No package is published. The command also produces a self-contained
counter site under `audit/site` and separate original and revised TodoMVC
`dist` directories for both emitters. The Todo directories contain the JS,
declaration, entry, checked runtime and bundle, without the browser test sites.

## Try the adapter

The two production inputs share one bindings file. The opt-in command checks
its complete symbol inventory across the pair. Use a new output directory.

```sh
mkdir "$NEW_RUN/pair"
"$NEW_RUN/bin/llbc-emit-js" --shared \
  "$NEW_RUN/inputs/counter.llbc" "$NEW_RUN/pair/counter.mjs" bindings.json \
  --with "$NEW_RUN/inputs/host.llbc" "$NEW_RUN/pair/host.mjs" \
  --host-bindings counter-host-bindings.json
```

For a single module omit `--with` and provide only the applicable bindings.
For example, the counter alone uses `{"exports":{"update_count":"update"}}`.
The host requires explicit reviewed authority. The production import table
alone cannot authorize a host call. The adapter delegates declaration and
signature checks to the existing static-text resolver and requires every
configured capability to be used. It accepts one hosted unit per invocation.

Only public, unambiguous crate-level normal functions are eligible. A
single-module `export_only` list uses Rust names before renaming. Unknown,
duplicate, empty, private or excluded selections and unused renames fail.
Selecting a subset retains the shared compiler's reachable-dependency scope.
The adapter does not audit all unselected bodies. The public subset has
u32, bool and byte-slice parameters, scalar, unit and record results, and
nested value records with `owned_collections`. The compiler builds the
entire requested set before opening files. It requires new paths and removes
files created by the invocation on ordinary write errors. Cross-file publication
has no crash-atomicity guarantee. The old CLI retains its original write behavior.

## Interpreting a run

At the #220 base the matrix has 216 primary invocations. The 76 emissions and
140 expected refusals include legacy controls and known migration gaps. Each
of 93 opt-in operations also runs in a standalone Rust crate linked against the
same Cargo library artifacts, without the legacy entry point or printer. That
replay must reproduce both outputs byte for byte or the exact refusal. The
separate output-collision control is excluded from these counts.

| Input or option | Required observation |
| --- | --- |
| Counter and npm host | Real two-root and three-root modules, exact reviewed JS and declarations, strict TS, native and seeded comparisons, signed zero, failure order and later clicks in Node. |
| Aliases and selections | Check all 52 aliases on the unit CLI. The one-root manifest must differ from the genuine mutable wrapper. The old keyword declarations produce TS1359, so compare the new aliases against valid unrenamed declarations. The legacy partial-selection control must be refused by the adapter. |
| Scanner, checked addition, guard order, records | Check plain scanner and index modules at both widths, all eight flag combinations on checked addition and Todo, guard traces against native, record aliasing and selected exports. Unsupported output profiles, including add-only requests, fail closed on the adapter. |
| Unsigned ABI | Check the direct unit's width-dependent signatures and values. Both the legacy CLI and adapter refuse this wider interface. |
| Typed Option and named callback hosts | Check the working legacy traces and explicit shared refusals, including missing and contradictory authority. Closure callbacks remain refused. |
| Standalone Todo and JSON | Preserve full-root failures, including the narrower adapter's refusal of nested module paths. Keep the legacy profile checks. |
| Revised and pinned original TodoMVC | Use each generated DOM manifest unchanged. Require both direct unit view flags, repeat emissions and bundles, exact export sets and strict two-way declaration comparisons. The adapter refuses the DOM profiles. |
| Malformed controls | Require normal exit 1, exact stderr, empty stdout and neither output. Spawn errors, signals, resource failures, unexpected diagnostics and partial artifacts fail the run. |

## Integration and proof boundary

Keep the early return in [main.rs](../../emitter/src/main.rs) separate from
[the adapter](../../emitter/src/shared_cli.rs) during review. Run this directory's
script alongside #213 on the combined tree. It needs no edits to the common
inventory or CI. Review any changed refusal or hash against fresh sources before
updating the expected cases. Preserve the independent legacy references.

The audit compiles the scalar Lean dependencies, compares generated Rust
bindings, parses the emitted counter with JsCore and regenerates the complete
#217 source certificate. It checks its SHA-256 against the kernel-checked
round-one artifact. This establishes reproducibility of those bytes. The
full kernel replay with CounterSpec and the thirteen negative controls still
belong to the pinned proof build. That certificate covers the two counter
exports under JsCore assumptions. It gives no general proof of the adapter,
host, TS declarations, scanner, bundles or browser execution.

Before any production decision, retain the complete pinned Linux workflow,
native and Core comparisons, Lean proofs and mutations, scanner size budget,
and actual Chromium and matched-browser gates for the counter and both apps.
