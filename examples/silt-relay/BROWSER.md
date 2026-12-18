# Browser migration checklist

Vetch-emitted JavaScript is the target default for the public game. The direct
Rust-to-WebAssembly build is a comparison, not the default or an automatic
fallback. The emitted simulation is not available yet.

The preview's Rust simulation, scene renderer, sprite renderer, and browser
controller are different components. Compiling the simulation to Wasm does
not compile the webpage or the renderer through Vetch.

| Surface | What the game needs | Existing Vetch support and remaining work |
| --- | --- | --- |
| Simulation | Fixed tile map and state, flood/air, collision, tuning, creature and wrench | Native Rust can build the entire current core as a no-import Wasm module. The same source is not admitted as emitted JS; see the extraction probe below. The simulation now has a caller-owned `Run`; only the Wasm comparison adapter has a singleton. |
| Frame loop and input | Frame timestamp, keyboard repeat and release, two simultaneous pointer captures, visibility and blur cleanup | #510 has experimental generated frame and pointer profiles. The game needs one composite profile that also forwards the keyboard and document lifecycle events it uses. Test two pointers and cancellation independently. |
| Renderer | Canvas 2D context/properties, raster and canvas-to-canvas copies, path fill/stroke, gradients, transforms, floating-point geometry, pixel-buffer writes, device-pixel sizing | The base browser crate has a Canvas 2D subset. Test exact calls such as nine-argument `drawImage`, image-data reads/writes, gradient stops, state/alpha, transforms, and image asset decode. Batch pixels per frame, rather than crossing the browser boundary for each pixel. This includes the creature atlas and water/depth draw order. |
| Startup and UI | Generated JavaScript startup by default; same-origin Wasm load and explicit export dispatch for the comparison build, image and local font readiness, CSS custom properties, ARIA, dialog and fullscreen including rejection fallback | #510's same-origin asset fixture is a starting point, not a game loader. Verify a composed generated boundary for the Wasm ABI and Promise callbacks, dialog/focus, fullscreen from user activation, and iPhone layout fallback. |
| Sound | Local procedural tones, user-gesture resume, timed gain, oscillator creation and stop | The AudioBuffer playback profile in #510 covers a different API. Model the oscillator/gain operations in the shared host or synthesize equivalent PCM in Rust and test the already-generated buffer playback path. |

The comparison adapter uses Rust 2024-compatible export attributes and is
excluded on native extraction targets. The earlier pinned Charon probe
confirmed a separate emitter limit: the unmodified preview failed at
`dsq: copies of non-scalar places are outside the subset` for an `f32` copy.
The scalar map lookup runs as emitted JavaScript and matched the comparison
Wasm on 3,362 checks. An experimental emitter also runs a scalar read of
`Run::start()`. The full simulation is still blocked: the emitter must lower
the floating-point casts and references used by gameplay, and the compiler
changes need production proof coverage. See [the comparison render probe](render/render-frame.md)
for the independently checked Rust/Wasm floor and water path.

Before publication, build and select the Vetch-emitted JavaScript game by
default (no handwritten production JS). Keep direct Wasm as a separately
labelled comparison. Preserve the original on-device controls and rendering, and
verify desktop and mobile play in Chromium and WebKit: cold load and zero
third-party requests, look and walk at the same time, cancel movement on
interruption, wrench repair, tune all relays, reach the lift, visible
water/creature, sound opt-in, and fullscreen or the viewport fallback.
Compare browser game results against the native gameplay tests. Do not claim
cross-backend parity or Lean coverage without separate evidence.
