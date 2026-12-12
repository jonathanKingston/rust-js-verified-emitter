# Live renderer integration

This branch starts at `0f9ba45056f8642131a98522ce4ac20f3f08f9be` (#204).
It compiles the unchanged revised renderer and dependencies for the live
apply continuation. It does not select a new entry point in production.
Use the entire branch, including the test separation in `818627f2` and
the release checks in `53783e06`.

## Assemble inside `llbc_unit`

1. After checking the constructor, retain one plan for its original source.

   ```rust
   let renderer = external::Renderer::check(
       source, plan.initial.observe, plan.state, &records, witnesses,
   )?;
   ```

   The two IDs come from `registration::check`. The delegate checks the
   original save and render sites and the model and editing fields. The
   renderer resolves the model projection, header, row helpers and cursor
   by declaration and call identity. No workload names are used for selection.

2. Include `renderer.callees()` in the private dependency loop in
   `lower_selected` and `renderer.hosts()` in the authorized host loop.
   These arrays carry nine ordinary private roots and fourteen direct
   authorities. Normal discovery validates transitive dependencies, including
   the optional handle helper and checked append and insertion imports.
   Several entries can overlap constructor dependencies. Keep the normal
   declaration and authority deduplication. The renderer itself is a live
   role, so it must stay out of ordinary scalar discovery.

3. Once the constructor has enrolled the actual parent, model, row and enum
   layouts, and the unit has an external ABI, append the private functions
   and insert their entry into the live role map before building live apply.

   ```rust
   let id = renderer.declaration();
   if live_roles.contains_key(&id) {
       return Err("duplicate live renderer role".into());
   }
   let signature = renderer.append(unit)?;
   live_roles.insert(id, signature);
   ```

   The returned `CallSignature` takes `ApplyLayout::model_type()` and
   `ApplyLayout::editing_type()` in order and returns unit. Pass its
   `function` as the render argument of `external_core::lower_live_apply`.
   It requires the same source instance, a readonly external model, and an
   optional u32 observation of the original parent field. An assembly error
   restores the input function and capability lengths.

4. The integrating branch owns the writer, handler reachability, initial
   apply and live caller. At #204, `registration::lower` passes a shared
   Core-owned parent into the initial observer. Its `RecordRef` cannot be
   passed to this live signature. That transition requires the enclosing
   storage contract. Do not register this function as an ordinary
   `init.observe` helper. The test root supplies an external App, shares
   it, captures the model and editing fields and calls the live renderer.
   It exercises neither the owned-to-live transition nor registration
   dispatch. It includes the original view as an ordinary dependency to
   enroll layouts without a mount root. The live body uses the checked
   external view and cursor schedule.

## Focused reproduction

Run from the repository root with the pinned Rust and Lean toolchains,
Node and a headless Chromium executable. `LLBC_REVISED_TODO` and
`LLBC_REVISED_TODO_HOSTS` point at the unchanged extraction and bindings.
Set `DIST` to the corresponding generated production directory with
`todo-dom.mjs`, `dom-checked.mjs`, `dom-idl.mjs` and `scalar.mjs`.
Set `CHROME` to the executable and `RENDER_BUILD` to a fresh absolute
output directory. The Node and browser tests require fresh subdirectories.

```sh
set -eu
export LLBC_REVISED_TODO LLBC_REVISED_TODO_HOSTS RENDER_BUILD
export CARGO_PROFILE_TEST_DEBUG=0 CARGO_PROFILE_DEV_DEBUG=0
mkdir -p "$RENDER_BUILD/lean"
cargo test --locked --offline --manifest-path emitter/Cargo.toml \
    --target-dir "$RENDER_BUILD/emitter-target" -j 1 --lib \
    revised_todo_renderer:: -- --ignored --test-threads=1
dir=emitter/src/llbc_unit/external/revised_renderer
node "$dir/oracle.mjs" "$DIST" "$RENDER_BUILD/render.mjs" "$RENDER_BUILD/trace"
node "$dir/browser.mjs" "$DIST" "$RENDER_BUILD/render.mjs" "$CHROME" "$RENDER_BUILD/profile"
export LEAN_PATH="$RENDER_BUILD/lean"
for proof in BrowserWire BrowserPlatform TodoSnapshot BrowserBoundary CoreHostResult CoreRenderer
do
    lean -DwarningAsError=true --root=proof -o "$LEAN_PATH/$proof.olean" "proof/$proof.lean"
done
```

## Evidence and limits

* Four extraction tests include 18 source mutations, two binding failures
  with rollback, Core validation and two independent byte-identical Oxc
  emissions. The revised tests run under the existing `revised_todo_`
  selector. All 19 tests in that group passed. The ten frozen renderer
  controls passed on their own pinned input. Five standalone target tests
  and strict Clippy for the emitter library and tests also passed.
* The Node oracle compares exact host arguments, order, surviving handles
  and termination against a scratch export of the production body. It
  matched eight successful histories, 336 thrown exceptions, 200 returned
  errors and 109 missing queries. It separately checks rejection of 200
  malformed results by the generated decoder.
* The browser oracle uses the generated Web IDL and checked host with real
  DOM nodes. It compares five consecutive renders, node identity, selection,
  active inputs, focus before scrolling with `block = nearest`, and both a
  DOMException and an unrelated exception during focus. Only the reference
  module gains test exports. The shared module runs byte-for-byte unchanged.
* `proof/CoreRenderer.lean` checks twelve model lemmas on decoded results,
  continuation order, optional lookup and the successful cursor walk. This
  leaves the Rust recognizer, Oxc bytes, Web IDL and browser behavior to
  their separate checks. No whole-application proof or browser gate is
  claimed here.

The following SHA-256 values identify this isolated run. Function numbering
will change when additional application roots are linked.

| Artifact | SHA-256 |
| --- | --- |
| LLBC | `17b5eae6f976cbc84ea4719c5cd8fa58dd1b8b858503d07f726d2404c21d61e6` |
| Bindings | `d23d9aa223ea662a62df26df81cc5b9e67f4eb58aaf215c0adb317bad8714bf5` |
| Production module | `d9ef15d4b72c037dfbb33232fe0246daa22a1a7cf2ab3cf553ae75cddd237b65` |
| Isolated renderer | `626e0c35d1e48eea0360e2bc23af31bc13fd4b61831b57e54b4b077a67fb14d2` |
