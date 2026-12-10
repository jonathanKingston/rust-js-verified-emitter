# Current-prefix Core storage foundation

This scoped integration ports the typed record-storage API and ordered Core
interpreter from original #59/#60 onto the reviewed unsigned-interface prefix
#86. It admits no additional Rust source or JavaScript storage operation.

Opaque handles retain context, nominal layout, profile and read/write capability.
Read-only access does not imply uniqueness or frozen aliases. Projected handles
retain captured child identity; snapshots and by-value writes copy each occurrence.
Calls share the store and retain writes performed before a later failure. All
source/public reference interfaces and Oxc storage instructions remain refused.

The current diagnostic tools explicitly refuse handle outputs. Public declaration
printing also refuses reference results; a direct both-profile/access test guards
that boundary. Existing scalar/record interfaces remain unchanged.

The machine receipt distinguishes the first failed emitter compilation from the
corrected passing run, and unchanged previously checked model sources from fresh
checks. Twelve small storage/effect laws were kernel checked without custom axioms
or sorry; actual Rust/Core TypeFact, heap, alias, frontend and JavaScript bridges
remain open. The complete Linux merge gate and actual combined-tree equality are
still required. Original branch references and all failure/evidence files remain.

The draft now includes final #87 compiled-exporter reuse prefix d65417a.
All67 Rust/build inputs remain byte-identical to the accepted05de checkpoint;
79 Node and50 Python light checks passed on the union. Its old pre-prefix CI
run48561626305 was cancelled and is excluded; a fresh authoritative gate is
required on this combined prefix. Both87 and86 precede this storage stage.
