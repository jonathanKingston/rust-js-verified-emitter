# Tab audio

`tab_audio.rs` owns capture admission, session state, cancellation, and the
button and status text. Vetch compiles it to `../tab-audio-core.mjs`. The
site's browser binding module supplies the picker and Web Audio methods, owns
their handles, and forwards native callbacks. It does not record or export
shared audio. The existing file mixer is separate.

To rebuild, use Charon e24d723784bbaf54f33165d3b50ef1fe056de168 and build
`llbc-emit-js` from Vetch 486b6c86950802aa24cb4a4275bc08f0b8386467 with
`cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js`.
Set `CHARON` and `VETCH_EMITTER` to the absolute executable paths and run
`bash music/source/build.sh` (`--check` compares the generated file).
Run `node --test music/tab-audio.test.mjs` to test the emitted controller
through browser API stand-ins.
