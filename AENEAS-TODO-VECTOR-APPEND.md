# TodoMVC vector append in the Aeneas path

The opt-in `--closed-calls --vector-append` source mode recognizes the pinned
`Aeneas.Std.alloc.vec.Vec.push` definition at its concrete element type. It
checks the vector, the item, and the result against the same vector layout.
The functional IR evaluates a fresh vector with the existing prefix and the
new item. Its Lean model bounds the result by `U32.max`, the dense-vector limit
in the candidate Core/Oxc operation.

`proof/AeneasVectorAppend.lean` relates the pinned source operation to an
append under that bound. The generated fixture certificates prove source
and callee equalities and the exact interchange bytes. They cover two
sequential appends, booleans, and nominal records. A coherent mutation that
repeats the first operand passes the byte check and fails the source check.
Public vector inputs still hit the existing decoder refusal. The mode
composes with `--borrowed-text` to probe the unchanged TodoMVC function.

The shared `VectorAppend` operation from `8ff84d2` has a separate acceptance
receipt on the LLBC candidate branch. The shared backend checked out with
this Aeneas branch still refuses the vector-append IR. The test-only overlay
copies the candidate's append rules and Oxc helper from that exact revision
into a temporary directory and connects them to the typed Aeneas node.
The overlay keeps the comparison isolated from the main LLBC worktree.

The unchanged `TodoCoreModel.add` now gets through the text operations and
`Vec.push` in the source reifier. It next refuses the public
`Result (Bool × Model)` signature and produces no interchange or certificate.
The model's vector and enum parameters still require their own input codecs.
The fixture only establishes the bounded append case.

## Bounded replay

Build the candidate runtime in the temporary directory printed by the overlay
tool. Use a separate Cargo target directory, the pinned Charon/Aeneas bundle,
and a Lean stage built from this revision including `AeneasVectorAppend.olean`.

```sh
candidate=$(python3 tools/aeneas_vector_append_candidate.py)
cargo build --locked --manifest-path "$candidate/emitter/Cargo.toml" \
  --bin scalar-unit-emit --bin scalar-unit-check
node tools/aeneas_vector_append.mjs STAGE BUNDLE LEAN BASE_EMITTER \
  CANDIDATE_EMITTER CANDIDATE_CHECKER "$candidate/vector-append-candidate.json"
```

The replay records both runtime identities, the fresh source hashes, the
native/Core/Oxc rows, the proof and refusal logs, and the next unchanged
TodoMVC refusal.
