# rust-js-verified-emitter

Compile a subset of ordinary Rust to JavaScript ES modules, with Lean proofs and
translation validation for the parts that are verified.

The compiler reads Charon's structured LLBC (Rust's MIR after borrow checking)
and writes an ES module plus TypeScript declarations. For selected demos,
Aeneas turns the same LLBC into a Lean model of the Rust program. Lean checks
properties of that model and, for selected builds, that the emitted JavaScript
computes what the model computes.

This is a research prototype. The accepted Rust subset is small, and only some
outputs carry a proof. [What is verified](#what-is-verified) says exactly which.

## Status

- **Public, AGPL-3.0-or-later.** See [License](#license).
- **Two backends.** The default emitter (`llbc-emit-js`) builds the shipped
  counter, streaming Markdown scanner and TodoMVC demos. The shared backend
  (Rust → typed Core IR → Oxc AST → JS) is the replacement in progress. It takes
  input from either LLBC or Aeneas.
- **Shared backend can ship the demos.** `JS_BACKEND=shared bash tools/build.sh …`
  builds TodoMVC and the counter with the shared backend, and both pass the same
  browser tests. The default emitter stays the production default, because the
  shared output is still larger (TodoMVC is about 1.5× after minify and gzip) and
  slower on its default profile. [BENCHMARKS.md](BENCHMARKS.md) has the numbers.
- **Shared backend conformance.** Across its separately enabled profiles the
  shared LLBC path emits all 148 of 148 interfaces in the existing emitter's
  fixtures (18 of 18 whole modules). The plain `--shared` selection covers 114 of
  148. See [emitter/SHARED-CONFORMANCE.md](emitter/SHARED-CONFORMANCE.md).
- **Generic checker.** The full build checks the Aeneas counter and shipped
  scanner with the [generic driver](TRANSLATION-VALIDATION.md#any-aeneas-unit-the-generic-driver).
  It supports selected loops, calls and records. The scanner-specific proof
  also covers heading-count overflow, which the generic check leaves out.
- **CI** runs a ~7 minute quick tier, then the ~85 minute pinned full gate, on
  every pull request and every push to `main`. Docs-only changes skip both. See
  [CI.md](CI.md).

## Compile your own crate

This takes a library crate and produces `crate.mjs`, `crate.d.mts` and the
`scalar.mjs` runtime it imports. It uses the default emitter. The steps below
were run on Linux x86-64. On macOS, use the Aeneas bundle for your platform.

### 1. Install the pinned tools (once)

```sh
git clone https://github.com/jonathanKingston/rust-js-verified-emitter
cd rust-js-verified-emitter

# Rust: the nightly that Charon is built against
rustup toolchain install nightly-2026-11-25 --profile minimal \
  --component rustc-dev --component rust-src --component llvm-tools

# Lean 4.36.0 (elan reads ./lean-toolchain)
elan toolchain install leanprover/lean4:v4.36.0

# Charon and Aeneas: the pinned release bundle
mkdir -p ../aeneas-bundle
curl -L https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.06-7d2dc39/aeneas-linux-x86_64.tar.gz \
  | tar -xz -C ../aeneas-bundle
```

Node 20 or later runs the output. You don't need Mathlib, Chromium or `npm ci`
to compile a crate. You only need them for the full verification suite.

### 2. Compile the example

[`examples/quickstart`](examples/quickstart) is a small crate with a record, an
enum with a payload, a `&mut self` method, a loop and `checked_add`:

```sh
bash tools/compile_crate.sh ../aeneas-bundle \
  examples/quickstart examples/quickstart/bindings.json out/quickstart.mjs
node examples/quickstart/check.mjs out/quickstart.mjs
```

Use a fresh output directory and reserve `scalar.mjs` for the runtime.
The first run builds the emitter (about a minute). After that a compile takes a
few seconds. The output looks like this:

```ts
// out/quickstart.d.mts
export function play(hits: number, value: number): number;
export function clampAdd(a: number, b: number, max: number): number;
```

```js
import { play, clampAdd } from "./out/quickstart.mjs";
play(3, 10);              // 60
clampAdd(0xffffffff, 1, 7); // 7: checked_add returned None
for (const args of [[-1, 2], [100000, 100000]]) {
  try { play(...args); } catch (error) { console.log(error.message); }
}
// Expected a Rust u32
// Rust panic
```

`tools/compile_crate.sh` runs four steps, which you can also run by hand:

1. `cargo build` the emitter in `emitter/`.
2. Generate `scalar.mjs` with the verified Lean scalar emitter (`proof/ScalarEmitMain.lean`).
3. Extract LLBC with `charon cargo --preset=aeneas --sysroot=default --no-dedup-serialized-ast`,
   under `RUSTUP_TOOLCHAIN=nightly-2026-11-25` with overflow checks on.
4. Emit with `target/emitter/debug/llbc-emit-js CRATE.llbc OUT.mjs bindings.json`.

### 3. Bindings

`bindings.json` names what crosses the JavaScript boundary:

```json
{
  "exports": { "play": "play", "clamp_add": "clampAdd" },
  "imports": { "format_count": ["./host.mjs", "formatCount"] }
}
```

`exports` renames public functions. Unlisted functions keep their Rust names.
Use `"export_only": ["play"]` to expose just that function. `imports` maps Rust
functions declared in an `unsafe extern "Rust" { safe fn … }` block to a module
and export. The emitter trusts imported JS to honour the Rust signature. See
[`src/host.rs`](src/host.rs) and [`bindings.json`](bindings.json) for a working
host import.

### 4. What compiles today

In the default profile, exported functions take and return `u32`, `i32`, `f64` or `bool`.
They can also return local records and `Result`. Inside the crate you can use:

- Boolean logic including `!`, ordering comparisons on `u8`/`u32`/`usize`,
  `if`/`else`, `while` loops with `break` and `continue`, integer `match`,
  local enums (fieldless, or with payloads) and `Result`.
- `for` loops over `a..b` and `a..=b` on `u32`/`i32`/`usize`, their `.rev()`
  and `.step_by(n)`, arrays and slices of scalars (`for x in &arr`,
  `arr.iter()`), and `.enumerate()` of any of these.
- `usize` arithmetic. `usize` is 32-bit, as on wasm32, so it panics past
  `u32::MAX` where 64-bit native Rust would not.
- Scalar `const` items, private `Option` of a scalar or a tuple of scalars
  (a private fn can return one), matched with `if let`, `_` arms and guards,
  and `.unwrap()`, `.expect()` and `.unwrap_or()` on those Options and on
  `Result`. Shared borrows of scalars (`&u32`).
- Checked `u32`/`i32` arithmetic, which panics like Rust. Also `%`, bitwise ops,
  shifts, selected methods such as `wrapping_add` and `checked_add`, `f64` and
  supported numeric casts.
- Local structs, `&mut` borrows of locals and fields, methods, direct calls, and
  `?` on `Result` with a local error type.
- Generic functions and traits with static dispatch (monomorphised).

**Strings and vectors.** A crate whose functions use `String` or `Vec`, or
export a `&str` or non-byte slice parameter, is compiled with the owned
collection subset automatically (the same as `"owned_collections": true` in
`bindings.json`). Exports may then take `&str`, `&[T]`, `&Vec<T>`, records and
`Option`s of these, and return `String`, `Vec<T>` and records; JS sees
`string`, `Array` and plain objects. Inside, you can use `String::new`,
`push_str`, `+=` and `clear` on a local or field `String`, `+ &str`,
`to_string`/`to_owned`/`clone`, `==`/`!=`, `len`, `is_empty`, `contains`,
`starts_with`/`ends_with`, `replace`, `strip_prefix`/`strip_suffix`,
`split_once`, `trim`, and `Vec::new`, `push`, `pop`, `len`, indexing, `remove`
and `for x in &v` / `v.iter()`. That subset refuses trait implementations other
than enum `TryFrom`/`Clone`, `.unwrap()` on `Result`, and `&mut String`
parameters.

For [byte vectors](examples/byte-vectors), `Vec<u8>` crosses as an ordinary
array of integers from 0 through 255. A borrowed `&[u8]` still takes a
`Uint8Array`. Run the example with the same bundle as the quickstart.

```sh
bash tools/compile_crate.sh ../aeneas-bundle examples/byte-vectors examples/byte-vectors/bindings.json out/bytes.mjs
node examples/byte-vectors/check.mjs out/bytes.mjs
```

The [RustCrypto SHA-256 example](examples/rustcrypto-sha256) compiles
`Sha256::digest` through one structured LLBC graph. The `monomorphic`
binding selects a local entry and includes named crates for Charon to
specialize. The [trait](examples/mono-bytes) and
[array builder](examples/llbc-byte-builder) examples isolate these features.
To compile only a dependency function through the ordinary preset, use
`dependency_root` with `fixed_arrays` for fixed array references and block
slices.

The exported functions check their JS arguments on entry. Rust panics become a
thrown `Error("Rust panic")`, with no unwinding or `Drop`.

Some things are rejected with a message naming the function. The ones you are
most likely to hit:

| Rust | Error today | Workaround |
| --- | --- | --- |
| Iterators other than ranges, arrays and slices (`Vec`, `.map()`, `.filter()`, `.zip()` …) | `foreign Rust call …` and similar | `while i < n { …; i += 1 }` |
| `total += x` with `x: &u32` | `unsupported rvalue: Ref` | `total += *x` |
| `Option` of a record, `String` or `Vec` | `only local fieldless #[repr(u32)] enums are supported` | Return a local enum |
| `u8`/`u64`/`usize` public parameters | `public inputs must be u32, i32, f64 or bool` | Pass `u32` |
| `chars()`, `char`, `format!`, `split`, `Vec<String>` methods beyond the list above | `unknown variant \`Char\``, `foreign Rust call …` | Work on `&str` with the listed methods |
| A `&mut String` parameter | `unsupported write place` | Return the new `String` |
| Other std methods (`map`, `unwrap_err`, …) | `foreign Rust call "NAME"` | `match` explicitly |
| Non-scalar `const` items, tuples | `const items must be u8, u32, usize, i32, f64 or bool`, `only non-generic named records…` | Inline the value, use a struct |
| Closures passed around, `dyn Trait`, `async` | rejected | Named `fn` items for DOM callbacks |

Rust type and borrow errors come from `rustc` during the Charon step, as usual.
On `LLBC emission failed:`, the runtime and LLBC may already exist.
[ROADMAP.md](ROADMAP.md) tracks the full subset and what comes next.

**What you get for your own crate.** Lean proves properties of the
[scalar expression language](EMISSION-PROOF.md). The quickstart checks
fixed expectations in Node. It does not run native Rust or certify the
generated module. Compare your own module with native Rust on the same inputs.

### Using an agent

[`.claude/skills/compile-rust-to-js/SKILL.md`](.claude/skills/compile-rust-to-js/SKILL.md)
teaches a coding agent the same workflow: the build command, the subset, how
to rewrite rejected code and what the guarantees are. Claude Code loads it
automatically in this repository. To use it elsewhere, copy the folder to
`~/.claude/skills/`.

## Run the demos

Build first (see [Rebuild and verify](#rebuild-and-verify)), then serve the
repository:

```sh
npm ci
python3 -m http.server 8000 --bind 127.0.0.1
```

- [Counter](http://127.0.0.1:8000/browser/) and [its browser test](http://127.0.0.1:8000/browser/test.html).
  `src/update.rs` holds the counter. The generated `render` calls two host imports,
  implemented with `d3-format` and a DOM text update.
- [TodoMVC](http://127.0.0.1:8000/browser/todo/). The model, controller, view
  and DOM crate are Rust. `js-dom` is generated from Web IDL and follows web-sys
  names and signatures. See [TODO-DEMO.md](TODO-DEMO.md).
- The streaming Markdown scanner. See [SCANNER.md](SCANNER.md).

## Rebuild and verify

[CI.md](CI.md) has the clean-checkout Linux recipe, pinned archive checksums
and the full list of checks. In addition to the tools above, install Node 20+,
Python 3.10+ and a local Chrome or Chromium.

```sh
npm ci
python3 tools/prepare_proof.py ../aeneas-bundle
python3 tools/verify.py \
  --aeneas-dir ../aeneas-bundle \
  --chrome "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
```

On Linux, use the Linux Chrome path. `prepare_proof.py` fetches the Mathlib
modules Aeneas's Lean library needs. To rebuild JavaScript, declarations and proofs without the
browser or native comparisons, run `bash tools/build.sh ../aeneas-bundle`.
Set `JS_BACKEND=shared` to ship TodoMVC and the counter from the shared backend.

| Stage | Pinned toolchain |
| --- | --- |
| Charon and native Rust | Rust `nightly-2026-11-25`, `1.102.0-nightly` (`739adecd4`), Charon `0.1.336` (`e24d723784bbaf54f33165d3b50ef1fe056de168`) |
| Lean translation | Aeneas `nightly-2026.12.06-7d2dc39` |
| Proof checker | Lean `4.36.0` |
| Browser verification | Chrome for Testing `131.0.6778.85`, Linux x86-64 |

The Rust nightly is pinned to the one Charon is built against, so the pins
move together. A weekly workflow compares them with the newest Aeneas release
and opens a draft bump PR when they fall behind. Dependabot handles the other
dependencies.

## What is verified

The goal is to verify the compiler and what users depend on: the emitter, the
runtime, the DOM boundary and the JavaScript model. The demo apps exercise
those parts. Proving the apps themselves is not the goal.

The full verification suite includes these proofs and tests.

- **Scalar emission.** Lean proves that scalar expression lowering preserves
  evaluation, and that parsing the printed JS gives back the AST. `scalar.mjs` is
  generated from that Lean code. Checked `u32` addition goes through
  Lean-generated bindings checked during the build. See [EMISSION-PROOF.md](EMISSION-PROOF.md).
- **One JavaScript semantics.** `proof/JsCore.lean` is the target semantics. It
  is fuzzed against Node on 3,000 random programs plus the shipped modules.
  `proof/JsCoreSym.lean` is a symbolic executor over it, proved sound once.
- **Counter, four builds** (default emitter, Core/Oxc, Aeneas scalar unit, shared
  two-root LLBC). The kernel parses the exact generated bytes and checks that each
  export computes the Aeneas model, preserving the `0..=10` bound for counts
  that start in range. Mutation tests require 13–16 planted bugs per build to be refused.
- **Generic Aeneas certificates.** `proof/AeneasJsCoreCheck.lean` proves the
  checker sound. Each build still links its tree to the Aeneas model.
- **Scanner.** Alongside the generic check, `proof/ScannerCheck.lean` links
  the scanner loop to its model. The suite requires 23 mutations to be refused.
- **TodoMVC model.** Lean proves invariants of the Aeneas model of `src/todo.rs`,
  such as unique task IDs that are never reused. The shipped TodoMVC JavaScript has
  no source-to-JS proof.

Not proved: the emitter in general, the shared backend in general, code you
compile yourself, host modules and DOM glue, TypeScript declarations, and real
JS engines. Native/JS differential tests, Chromium tests, TypeScript checks
and rejection fixtures cover these instead. The trusted base is Rust, Charon,
Aeneas, the Lean kernel and the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). There is no `sorry`. [TRANSLATION-VALIDATION.md](TRANSLATION-VALIDATION.md)
lists the assumptions.

## Project notes

- [Roadmap and accepted Rust subset](ROADMAP.md)
- [Scalar emission proof](EMISSION-PROOF.md)
- [Translation validation and its assumptions](TRANSLATION-VALIDATION.md)
- [Streaming Markdown scanner](SCANNER.md) and [TodoMVC](TODO-DEMO.md)
- [Shared backend conformance](emitter/SHARED-CONFORMANCE.md) and [benchmarks](BENCHMARKS.md)
- [Generics and traits](emitter/GENERICS.md)
- [CI tiers and pinned inputs](CI.md)
- [Topcoat reuse and fixture coverage](TOPCOAT-COVERAGE.md)

## License

Licensed under the [GNU Affero General Public License v3.0 or later](LICENSE).
