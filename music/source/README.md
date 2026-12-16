# Tab audio

The Rust controller in `tab_audio.rs` owns the picker, capture rules, playback
state, and controls. `browser-bindings.json` only lists platform operations.
The manifest also supplies the argument types. Vetch generates both JavaScript
modules and `tab_audio_bindings.rs`, the Rust import declarations. The controller
denies unsafe code; only the generated extern block permits it.
The existing file mixer and spectrum renderer are unchanged.

Use Vetch [32f62efd](https://github.com/jonathanKingston/vetch/commit/32f62efdc83926ccf71c2aca3a2925f96b5d1792)
with its pinned Charon and build `llbc-emit-js` and `browser-host-bindgen`.
Set `CHARON` and `VETCH_EMITTER` to those absolute executable paths.
From the Pages checkout, run the shared tool in the compiler checkout:

```sh
python3 /path/to/vetch/tools/build_demo.py music/source/tab_audio.rs music/tab-audio-core.mjs \
  --browser-bindings music/source/browser-bindings.json --browser-output music/tab-audio-host.mjs \
  --browser-rust-declarations music/source/tab_audio_bindings.rs
```

Add `--check` to verify all three generated files without rewriting them.
