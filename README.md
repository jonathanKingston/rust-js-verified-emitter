# Vetch

Vetch is an experimental compiler from Rust to JavaScript for the browser. It emits standard ES modules
and TypeScript declarations, so you can import the result into a JavaScript app.

[Vetch demos](https://vetch.dev/) · [Quickstart](docs/QUICKSTART.md)

## Compile your own crate

Run the demos to see emitted JavaScript, WebAssembly and shared bytecode side
by side where available. To build your own module, follow the
[quickstart](docs/QUICKSTART.md) and compile the example crate, then import its
`play` function:

```js
import { play } from "./out/quickstart.mjs";

play(3, 10); // 60
```

## What is checked

Lean checks parts of the compiler and selected generated programs, including
counter and scanner builds. Other paths are covered by comparisons against
native Rust and by browser tests. Compiling a crate does not automatically
certify its output. See [what the checks cover](docs/TRANSLATION-VALIDATION.md).

## Reference

- [Rust support and common refusals](docs/RUST-SUPPORT.md)
- [Architecture and backend conformance](emitter/SHARED-CONFORMANCE.md)
- [Benchmarks](docs/BENCHMARKS.md) and [reproducible CI](docs/CI.md)
- [Roadmap](docs/ROADMAP.md)

## License

[GNU Affero General Public License v3.0 or later](LICENSE).
