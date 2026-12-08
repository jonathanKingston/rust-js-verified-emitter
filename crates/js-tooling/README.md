# Isolated Oxc wrapper (shared backend PR 1)

This standalone crate pins `oxc = "=0.162.0"` with only the codegen and
semantic features requested and default features disabled. Its committed
Cargo.lock pins the dependency closure; Oxc's transitive features/dependencies
are still present. The repository's pinned Rust nightly satisfies Oxc's Rust
1.98 minimum. Keep Oxc updates explicit and regenerate this lockfile deliberately.

The production emitter has **no dependency** on this crate. No emission rule,
binding, helper, template, generated artifact or existing Cargo lockfile changes.
The wrapper is included in the normal Rust lint and verification entry points.

## API

- `ast`, `allocator`, `span`, `syntax`: Oxc types exposed through this crate for
  initial integration; a restricted construction API is PR 2, not implemented here.
- `analyse_module`: parse JavaScript as an ES module, reject fatal and recovered
  parser diagnostics, then perform scope analysis with semantic syntax checks.
- `analyse_program`: inspect a constructed AST's bindings and resolved-reference
  ranges, including same-named shadowed bindings. Rejects non-JS/module profiles.
- `generate_module`: scope-check a completed AST, print without transforms or
  minification, and parse/scope-check the emitted bytes before returning them.

Scope reports own their strings and UTF-8 byte ranges; they do not retain arena
references. Ranges describe the input supplied to analysis, not durable symbol IDs.
Synthetic ASTs with zero spans consequently have zero ranges; reparse output for
real output locations. Unresolved names are reported, not forbidden. A future
host-global/import policy must check them. Analysis writes Oxc's interior IDs;
complete AST construction before calling it. Do not reuse stale analysis metadata.

The parser entry point validates source; generated functions are built directly
as ASTs. There is no wrapper API for raw JavaScript fragments. Raw JS in integration
tests is input/negative fixtures and the Node assertion harness, not runtime code.

## Tests

From the repository root:

```sh
cargo fmt --manifest-path crates/js-tooling/Cargo.toml --all --check
cargo test --locked --manifest-path crates/js-tooling/Cargo.toml --target-dir target/lint
cargo clippy --locked --manifest-path crates/js-tooling/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
```

Node is required (the production CI already pins it). Tests construct an exported
function and string literal without parsing snippets; check arithmetic precedence,
escaping and literal values with V8; exercise import and nested-shadow resolution;
and reject fatal parser errors, recovered errors, semantic syntax errors and wrong
source profiles. Node `--check` is independent of Oxc; Node execution checks the
emitted module too. No browser timing or large benchmark is involved.

## Trust and proof boundary

This is tooling integration, not a new compiler-correctness theorem. Oxc's AST,
semantic analysis, codegen and parser are trusted dependencies. Printing and
reparsing with Oxc is not an independent equivalence proof or full AST round-trip
certificate. Semantic analysis does not establish Rust typing, range, ownership,
effect or arbitrary constructed-AST validity. The wrapper does not promise to
catch every malformed hand-built AST or unresolved/temporal-dead-zone use.

No existing Lean theorem is extended or replaced. Core IR semantics, checked
arithmetic lowering, intended-binding validation and the concrete AST/source
bridge belong to subsequent PRs. Minification, transformers, bundling and scope
mangling are deliberately absent from this path.
