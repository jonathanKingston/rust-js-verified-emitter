# Current-prefix fixed-array Core integration

This ports the unique private fixed-array changes from #63 onto #89/#88/#87.
Flat immutable arrays carry element width and static length; creation, length,
get and set-copy are type checked. Full-width indices are checked before host
conversion; set-copy checks before allocating and preserves the original value.
No vectors, mutable array references, public array ABI or Rust array/slice source
admission are implied. Oxc array operations still refuse even when unused/dead.

Current unsigned diagnostic parsing and profile-directed declarations are retained.
Private array arguments/results now have explicit refusal coverage across element
widths and both profiles. Scalar/reference diagnostics retain their prior contracts.

The machine receipt records fresh Core/backend/emitter tests and strict all-target
lints. All13 previously checked model sources are byte-identical, including the10
CoreArrays laws; that is source identity, not a new kernel run. Small standard-axiom
models do not prove actual Rust/Core TypeFacts, heap, representation or printing.
A fresh full Linux gate on the actual eventual main-combined tree is required.
