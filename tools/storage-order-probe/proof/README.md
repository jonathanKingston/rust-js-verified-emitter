# Equality of the actual extracted functions

A separately authorized bounded proof run freshly compiled the exact extracted
[Order.lean](Order.lean), then kernel-checked
[SameFunctionalResult.lean](SameFunctionalResult.lean):

```lean
import Order

theorem same_functional_result : StorageOrder.write_before = StorageOrder.write_after := by rfl

#print axioms same_functional_result
```

Both compilations exited 0 with pinned Lean 4.36.0/Aeneas and the required
`-j1 -M4096 -DElab.async=false -DwarningAsError=true` flags. Imported Aeneas
library dependencies were already prepared; no download, source change, custom
axiom, sorry or native oracle was used. The exact extracted source was unchanged.

[equality-build.log](equality-build.log) prints:

```text
'same_functional_result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The successful [order-build.log](order-build.log) is empty. The separate
[reproduction.json](reproduction.json) records versions, flags, commands,
status, source/log sizes and hashes. This check supplements the original paired
extraction/native cohort; that cohort's own metadata correctly records that no
Lean check ran during its initial execution.

This theorem proves equality of the two actual extracted functional functions,
for their complete typed signatures. It does not prove either original Rust
function has the same mutable-heap/error observations, nor any LLBC/Core/Oxc,
printing or native JavaScript preservation bridge. The native/legacy probe still
observes different first.left values after overflow. No browser/full gate or
new performance measurement was run.
