# Browser host profiles

A profile pairs a safe Rust API in `js-dom` with the JavaScript adapter
that Vetch generates. Apps import the API; they do not maintain an import
table or JavaScript bridge.

`tab_audio.json` is the profile for the music visualizer. It covers the
browser picker, media tracks, Web Audio, and the page callbacks the app
implements. It expects the existing local `live-stage.mjs` renderer.
It is opt-in, and does not change the ordinary DOM bindings.

When changing a profile, regenerate the Rust module with
`browser-host-bindgen browser-rust/js-dom/profiles/tab_audio.json --rust-declarations browser-rust/js-dom/src/tab_audio.rs`.
The shared demo builder checks that the declarations and profile agree.
