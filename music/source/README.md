# Tab audio

`tab_audio.rs` implements the visualizer's capture rules and controls. Its
browser API comes from `js_dom::tab_audio`; the app does not declare host
functions or maintain a browser manifest.

Use Vetch [2d4791f3](https://github.com/jonathanKingston/vetch/commit/2d4791f3419a79925e064dc4ce1d1e89dd77cb77).
With its pinned Charon, build `llbc-emit-js` and `browser-host-bindgen`
and set `CHARON` and `VETCH_EMITTER` to the executable paths.
From the Pages checkout:

```sh
python3 /path/to/vetch/tools/build_demo.py music/source/tab_audio.rs music/tab-audio-core.mjs \
  --web-profile tab-audio --browser-output music/tab-audio-host.mjs
```

Add `--check` to verify both generated JavaScript files without rewriting them.
