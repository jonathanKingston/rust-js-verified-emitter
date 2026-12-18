# Silt linked comparison renderer

This opt-in Wasm comparison module links the render planner to an immutable
borrow of the live explicit `Run`. It neither copies world state per frame
nor compiles or duplicates a second game source. The default simulation is
unchanged when `linked-render` is disabled; there are no new browser imports.
This is not the Vetch-generated JS backend or a production Pages change.

The Rust frame computes wall and cabinet geometry, raised deck/riser
occlusion, creature strips and the floor texture. The floor samples the same
water and height as sprite occlusion; its dry textures, animated reflections,
foam, reduced-motion clock and final RGBA8 quantization match the v10 painter.

## Bounded differential ABI

- `render_frame_open(width, height, angle, time_ms, flags)` returns a nonzero
  frame token. Flag bits are title, reduced motion, and loaded atlas.
- `render_column_count(token)` and `render_column_value(token, column, field)`
  report columns. Corresponding `render_fragment_*` and `render_creature_*`
  exports report visible fragments and sprite strips.
- `render_floor_rgba(token, i)` returns one packed little-endian RGBA8 pixel
  from the fixed 384×176 texture; transparent black for an invalid index or
  stale frame. It is a differential/testing ABI, not a per-pixel browser
  upload design. The browser should use one checked batched transfer.
- Invalid opens retire earlier tokens. Value getters for geometry return
  NaN on invalid input; count getters return zero.
- The optional `render-probe` feature exposes a floor-depth getter only for
  tests, not for the normal comparison export manifest.

## Verify in a working checkout

```sh
rustc +stable --edition 2024 --crate-type cdylib --target wasm32-unknown-unknown \
  --cfg 'feature="linked-render"' --cfg 'feature="render-probe"' \
  -C opt-level=z -C panic=abort -C strip=symbols \
  examples/silt-relay/relay.rs -o /tmp/silt-linked-probe.wasm
node /path/to/verify-frame-repro.cjs /path/to/exact-v10-dist /tmp/silt-linked-probe.wasm
```

The test validates both original v10 oracle inputs by hash and extracts its
actual draw pass to capture ImageData. The oracle is supplied locally and
not part of this patch. The test checks exact RGBA, Float32 depth and gameplay
state, plus bounded deltas for projected geometry where engine trigonometry
differs. It covers occlusion, different viewport widths, dry/flooded water,
motion settings, creature encounters, and stale/invalid input controls.

Pending: checked batched pixel transfer; generated Canvas dispatcher; exact
ceiling and wall shading, HUD, audio and input wiring; shipped frame timing;
and a full visual browser playthrough. No generated JavaScript or WebAssembly
is checked in.
