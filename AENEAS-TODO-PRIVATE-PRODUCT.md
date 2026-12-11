# TodoMVC private product evidence in Aeneas

An extracted Rust `&mut` function can return a functional product such as
`Result (Bool × ScalarState)`. The first component is the ordinary result. The
second is the updated value available on successful return. The ordinary public
exporter still refuses product signatures.

The opt-in `--private-product-results` flag on a closed-call export certifies
these results with the existing product and record encoding. The exact byte
certificate includes a `private_aeneas_result` envelope. The public emitter and
Core command-line checker reject that envelope. The changed mode leaves product
parameters, source-module ownership, and composite parameter decoders subject
to their existing checks.

The Rust fixture uses an actual `&mut` helper and an independently extracted
public observation function. The latter owns its receiver locally and returns
an ordinary nominal record. It uses the existing private product support and
runs through the normal native, Core and Oxc paths. A second Rust fixture path
writes a field and then traps on checked addition. The native observer still
sees the write. Lean checks that the extracted result is `Result.fail` with
no returned receiver. A mutable public entry would need a shared effect
representation that preserves the write before propagating the failure.

The unchanged TodoMVC `add` retains its ordinary public product refusal.
With the split extraction, the private adapter reaches the existing
source-module ownership refusal for records from `Todo.Types`. The combined
extraction with the checked borrowed-text definitions keeps Rust types and
functions in one module. Its first additional refusal is
`functional vector parameters require a separate decoder`. A separate enum
fixture reaches the corresponding enum-parameter refusal. Neither of those
refusals creates an interchange document or a certificate.

## Focused replay

```sh
node tools/aeneas_private_product.mjs STAGE BUNDLE LEAN EMITTER CHECKER
```

The tool records the fresh source and artifact hashes, Lean kernel output,
public rejection of the private envelope, and native/Core/Oxc observations.
A typed mutation that returns the old snapshot first passes the byte check
alone and then fails the source proof.
