# Silt Relay

An original first-person game set in a flooding research station. Repair and
tune its three relays, then return to the service lift. Raised ground protects
your air supply, and a creature appears once the station floods.

This is the **source-only** handoff of the current game. `relay.rs` is the
preview's Rust simulation with caller-owned `Run` state. `site/` preserves the page structure and
game styling, including dual touch controls, fullscreen layout, the creature's
sprite atlas, and two locally served OFL fonts. The page template references
Vetch's shared site header and logo; it is not included in any Pages build.
The atlas is original artwork. See [the font notices](site/fonts/README.txt)
for font provenance and accompanying licence files.

## Check the simulation

From this directory, with stable Rust (preview compiler: 1.97.1) and its
`wasm32-unknown-unknown` target installed:

```sh
out=$(mktemp -d)
rustc +stable --edition=2021 --test relay.rs -o "$out/relay-tests"
"$out/relay-tests"
rustc +stable --edition=2021 --target wasm32-unknown-unknown --crate-type=cdylib \
  -C opt-level=z -C panic=abort -C strip=symbols relay.rs -o "$out/relay.wasm"
```

The tests cover cabinet clearance, all three objectives and the lift, flood
timing, air recovery/failure, creature pathing and telegraphed attacks, and
wrench range, facing, and repair. The Wasm is a separate, import-free build;
it isn't checked in. The simulation has no singleton: each caller owns a `Run`. Only
`wasm_abi.rs` keeps one private instance per comparison module, preserving
the preview ABI for a synchronous browser event loop without shared memory.

## Before this can ship

The preview currently has a handwritten browser renderer and input/audio
controller. Neither script is included here. There is no Vetch-emitted game
entry point, no Pages deployment, and no Lean proof claim. Do not publish
the template as a playable app until the requirements in
[the browser migration checklist](BROWSER.md) pass.
