# Restricted storage and index AST builders

This combines the unique restricted-builder changes from #62/#65 on the current
storage foundation. Runtime JavaScript remains built through Oxc AST nodes.
Record writes use an owned visible symbol and fixed numeric ordinal. Indexed
reads/writes require an opaque NumericIndex token whose owned binding must be
visible. Creating a token alone does not bind it or authorize an indexed access.

A checked-index statement evaluates its source once, refuses nonintegers without
coercion, checks full BigInt bounds before Number conversion, and uses a static
u32 upper bound. The index's symbol is not exposed for arbitrary assignment.
Scope, ownership and reference-count checks still apply. The caller must establish
that this bound belongs to its target array; these builders do not prove a Core
array relationship or admit public arrays, pointers, fields or Rust source.

46 focused test executions (including native Node checks and compile-fail API
opacity) and strict all-target Clippy passed. Source inputs remained identical
after merging final storage/exporter dependency receipts. The machine receipt
retains exact source/tree/log identities. No new model theorem is claimed; actual
AST/native-JS semantics and printer preservation remain open. A fresh complete
Linux merge gate on the final main-combined tree is required before landing.

The draft now includes final #93 unsigned frontend prefix59d03a8 so its gate can
verify the intended main sequence88→93→89. All tested js-tooling inputs remain
byte-identical;85 Node and52 Python light checks passed on this union. No new
source model/AST preservation claim follows; the final full gate is required.
