# Tab audio

The Rust controller in `tab_audio.rs` owns the picker, capture rules, playback
state, and controls. `browser-bindings.json` only lists platform operations.
Vetch generates both `../tab-audio-core.mjs` and `../tab-audio-host.mjs`.
The existing file mixer and spectrum renderer are unchanged.

Use Vetch [cd0b3321](https://github.com/jonathanKingston/vetch/commit/cd0b332118ebf5c6daa8d59f38dacce07f54086a)
with its pinned Charon and build `llbc-emit-js` and `browser-host-bindgen`.
Set `CHARON` and `VETCH_EMITTER` to those absolute executable paths.
From the Pages checkout, run the shared tool in the compiler checkout:

```sh
python3 /path/to/vetch/tools/build_demo.py music/source/tab_audio.rs music/tab-audio-core.mjs \
  --browser-bindings music/source/browser-bindings.json --browser-output music/tab-audio-host.mjs
```

Add `--check` to verify both generated modules without rewriting either.
