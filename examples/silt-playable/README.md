# Silt Relay: JavaScript-first adaptation

A compact first-person station puzzle using the original map and theme. Repair
and tune three relays, then reach the lift. WASD, arrows and the touch buttons
control it; F repairs and E uses a nearby station.

The Rust logic and drawing are emitted as JavaScript by stock Vetch plus
the generated browser-binding tools. This first playable edition simplifies
the water, controls, renderer and game simulation; it does not claim parity
with the original encounter mechanics. The site shell, fixture and build
have no dependency on Wasm or third-party assets.

## Build

From a checkout with the generated browser-binding tools, set `CHARON` to
the pinned release, `VETCH_EMITTER` to the built `llbc-emit-js`, and
`VETCH_BROWSER_BINDGEN` to the built `browser-host-bindgen`. Then run:

```sh
sh examples/silt-playable/build.sh path/to/pages/silt-relay
```

Stage the generated directory under Pages as `/silt-relay/`. It contains
exactly `index.html`, `style.css`, `stage-core.mjs` and `stage-host.mjs`
when built into a clean directory. Do not check in the two generated modules.
