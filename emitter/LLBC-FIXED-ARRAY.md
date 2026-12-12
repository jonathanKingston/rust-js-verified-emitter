# Checked lookup in a private u32 array

The opt-in LLBC scalar unit admits the expression in [indexed_value](../src/host.rs)
and [palette](../tools/llbc_fixed_array_fixture.rs). For example, the former
returns 7 for index 0 and 11 for index 1. Input 2 is a valid u32 and raises
`Error("Rust panic")` at the bounds check. Input -1 fails earlier with
`RangeError("Expected a Rust u32")` at the public boundary.

[The leaf checker](src/llbc_unit/fixed_array.rs) requires a safe, public,
nongeneric `fn(u32) -> u32` and the full pinned Charon schedule for a private
array of 1 through 256 canonical u32 literals. It checks the array extent,
copies, cast to usize, shared loan, call and immediate dereference, including
the original local identities and unwind shape.
[The target resolver](src/scalar_core/vectors/index/fixed_array.rs) checks the
standard array and slice `Index` declarations, implementations and nested
witnesses, reusing the checked `SliceIndex` intrinsic. Neither the export
name nor the literal payload selects this path.

Only this closed leaf can discard the loans. Core constructs the literal
array, widens the checked input to usize, then uses the existing checked
`ArrayGet`. Index failure stops before the read. There is no new array ABI,
mutable access, escaping reference, arbitrary user-defined indexing, or
host authority. Other LLBC schedules require separate review.

## Reproduce

From the checkout root, use the pinned Rust toolchain with the wasm32 target,
the staged host LLBC, and pinned Charon. Set `bin` to the directory containing
the built `scalar-unit-emit` and `scalar-unit-check` binaries. Once the existing
`CoreScalar.olean` and `CoreArrays.olean` are in `$staged`, run

```sh
node tools/llbc_fixed_array.mjs "$bin/scalar-unit-emit" \
  "$bin/scalar-unit-check" "$staged/host.llbc" "$aeneas/charon"
LEAN_PATH="$staged${LEAN_PATH:+:$LEAN_PATH}" lean -j1 -DwarningAsError=true \
  --root=proof proof/LlbcFixedArray.lean
```

[The executable checks](../tools/llbc_fixed_array.mjs) compare native Rust,
Core and generated JavaScript for the original host input and the four-element
fixture extracted at both widths. They check repeated module and declaration
bytes, signed zero, invalid JS values, and 21 mutated LLBC inputs. Each mutation
must exit normally with status 1 and its expected diagnostic, leaving both
output files absent. A timeout or signal fails the test.

[The Lean model](../proof/LlbcFixedArray.lean) proves lookup agreement for
u32 inputs, agreement between 32- and 64-bit profiles and stopping on
out-of-bounds access. The Rust matcher, LLBC extraction, JavaScript runtime
and printed bytes remain outside these three theorems.
