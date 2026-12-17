# Exact add32: operational JavaScript fragment and Aeneas source

Opt-in experiment. From the repository root, run:

```sh
LEAN=/absolute/lean-4.36.0 AENEAS_LEAN_PATH=/absolute/aeneas-oleans:/absolute/dependency-oleans \
  experiments/f32-exact-add32/spec-fragment/check.sh \
  /absolute/charon /absolute/llbc-emit-js /absolute/patched-aeneas
```

Use the pinned tools documented in the parent experiment, plus an Aeneas build
that translates this primitive to `Float32.Model.add`. Supply its compiled
Lean backend and dependency import roots built with Lean 4.36.0.
A typical unpatched pinned Aeneas does not support this translation and should
fail. The script invokes both translators on the same fresh Charon LLBC.
It does not install or verify provenance of supplied executables, mutate
production coverage or invoke Node. See the parent experiment for separate
behavioral runtime controls. The original `check.sh` is unchanged.

For independent kernel rechecking of previously generated inputs, pass
`--existing-artifacts /absolute/add32.llbc /absolute/exact-add32.mjs /absolute/Add32.lean`
instead. This mode is not an extraction receipt and does not establish that all
three inputs came from one compiler invocation. Neither mode treats a hash as
proof. No generated module, binary or compiled proof is checked in.

The fragment fixes the meaning of Number addition and of its pristine
`Object.is`, `Math.fround` and `TypeError` bindings. It explicitly models
left-to-right guard evaluation, skips the numeric checks for non-Numbers,
distinguishes TypeError completion from parser refusal, and proves the raw
returned Number agrees with the unmodified generated Aeneas function for every
binary32 operand pair. Its Number carrier has one canonical NaN, distinct +0
and -0, and no mutable global environment. This is not a proof that any
ECMAScript engine implements these semantics. Runtime module parsing and
binding, representation/refinement, intrinsic identity and observable error
behavior still require separate justification. No certificate is issued.
