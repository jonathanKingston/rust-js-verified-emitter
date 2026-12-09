# Paired write-order results

On 2026-12-09 both roots admitted independently in the legacy emitter, and all
**eight native Rust / Node observations** matched. Fresh pinned Aeneas extraction
produced two functional declarations with **byte-identical signatures/bodies
after removing their respective declaration names**. A subsequent bounded
Lean 4.36.0 kernel check proved equality of these actual extracted functions
by `rfl`; see [the proof record](proof/README.md). Neither result establishes
Rust heap preservation or shared mutable frontend admission.

This is a separate cohort from the frozen five-root/20-case storage evidence.
No original five-root evidence or compiler was changed. The initial paired
extraction/native cohort ran no Lean check; its
[reproduction.json](evidence/reproduction.json) records
pins, flags, compiler binary and all archived artifact hashes. The full original
[LLBC](evidence/order.llbc), exact [source](evidence/order.rs), native/Node harness
inputs, generated Lean/JS, configs and logs are archived in [evidence/](evidence/).
The subsequent equality proof has separate [source/log/hash records](proof/)
and ran no broad gate, browser or timing job.
Preparation comments in those exact archived inputs still say UNEXECUTED; this
report records their later actual run.

## Actual native and legacy observations

Each function receives two **distinct** ordinary records. Initially first.left
is 31; second.left ranges over 0, 4, u32::MAX-1 and u32::MAX. The source difference
is solely whether first.left=7 occurs before or after the checked second increment:

```rust
pub fn write_before(first: &mut Pair, second: &mut Pair) -> u32 {
    first.left = 7;
    second.left += 1;
    first.left
}
pub fn write_after(first: &mut Pair, second: &mut Pair) -> u32 {
    second.left += 1;
    first.left = 7;
    first.left
}
```

The first three inputs have identical successful return/state observations in
both functions. For second.left=u32::MAX, both panic, but native Rust and legacy
JavaScript agree on the different caller-visible first records:

| Function | Outcome | first.left | second.left |
| --- | --- | --- | --- |
| `write_before` | Panic | 7 | 4294967295 |
| `write_after` | Panic | 31 | 4294967295 |

Both right fields remained 19 and 29 respectively. The exact output is in
[node.log](evidence/node.log). Rust was built with overflow checks and unwind;
objects stayed outside the catch_unwind closure, so observation did not use
returned/copyback values. No invalid native aliases or JS same-object test was
used in this paired cohort.

## Actual Aeneas output

The generated [Order.lean](evidence/Order.lean) has namespace `StorageOrder` and
contains the following exact declaration remainders for **both** `write_before`
and `write_after`:

```lean
  (first : Pair) (second : Pair) : Result (Std.U32 × Pair × Pair) := do
  let i ← second.left + 1#u32
  ok (7#u32, { first with left := 7#u32 }, { second with left := i })
```

The [body comparison](evidence/body-comparison.json) preserves both actual terms.
It first removes only each definition's own declaration name and trims outside
whitespace; those remainders are already exactly equal. A separate whitespace
normalization also compares equal. No arithmetic check, constructor, field,
argument, bind or operation was erased or rewritten to obtain this result.
There are no separately named backward functions in this extraction.

The archived LLBC retains two different ordered bodies and signatures with two
mutable record arguments. The output functional terms do not retain the
caller-visible difference between the two overflow observations. Equality of
these terms alone therefore cannot justify either original mutable source's
failure-state behavior. This strengthens the earlier evidence that storage
lowering needs original ordered-effect/borrow provenance or an enriched,
separately justified effect representation. It does not prove the correctness
of any such reconstruction or complete Rust-to-JavaScript heap preservation.

## Subsequent kernel-checked functional equality

The exact extracted Order.lean was freshly compiled, followed by this separate
importing theorem, both with `-j1 -M4096 -DElab.async=false -DwarningAsError=true`:

```lean
import Order

theorem same_functional_result : StorageOrder.write_before = StorageOrder.write_after := by rfl

#print axioms same_functional_result
```

Both compilations exited 0 under pinned Lean 4.36.0 and prepared Aeneas
dependencies. The axiom ledger was exactly `[propext, Classical.choice,
Quot.sound]`. No custom axiom, sorry, native oracle, relaxed theorem or edited
extracted source was used. Exact source, proof and logs are in [proof/](proof/).

This closes the question of equality between these two extracted functional
functions. It does not establish that either function preserves the distinct
caller-visible native/legacy heap states on failure; that bridge remains open.
