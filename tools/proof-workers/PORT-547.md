# Unsigned source specification and fixed-guard validation

Fresh original-serial and selected-two-worker builds at exact547 passed all
242 invocation identities/outcomes and157 artifacts. The unchanged full18
integration gate also passed at00:40:50.099Z on2026-12-10. The
measured850 tooling/results remain frozen separately. No compiler, Core, proof, build.sh or verify.py
source is edited by this change.

The only additional admitted revision is
`547b1b9384b70e769ebfe3c2b4043f7696a3184d`, with exact original build SHA256
`835d5279463f8a270d053e476ffdb163858ba24b9596daf51b0d4a262bc468b1`.
The original850 specification remains explicit. Unknown revisions, dirty tracked
sources, altered builds or changed suite anchors fail closed.

- The ninth whole driver is `aeneas_unsigned.mjs`, after the existing common
  barrier. Original `LlbcUnsigned` and `AeneasUnsigned` model commands remain in
  their original phases with identical flags/budgets. No proof is cached away.
- Source-audited expected invocation namespaces are immutable: the known231
  baseline gains two `build` model invocations and nine unsigned driver calls,
  giving an expected242. The fresh original serial run observed242, and selected
  two-worker use matched its complete actual ID/hash/outcome/axiom multiset and
  157 artifacts.
- Three existing unsigned exporter refusals have exact selected-name/diagnostic
  admission. Unknown runtime failures and fatal/internal/resource failures remain
  invalid. Pointer-width/signed cases remain refusals; this tooling adds no
  frontend admission.

## Raw-bound audit-report digests

Only the exact547 path
`target/browser-fixtures/aeneas-unsigned/report.json` receives this rule.
It is a driver audit report, not generated program data. It reports raw lengths
and SHA256 of exactly `Unsigned.llbc`, `Unsigned.lean`, `unit.json` and
`Artifact.lean`; source provenance can change their raw counts/hashes by run path.

Capture and comparison both verify every reported raw length/hash against the
retained raw artifact. Only `/files/NAME/bytes` and `/files/NAME/sha256` scalar
spans may then use the length/hash recomputed after the existing narrow source
provenance/path rules. Raw reports, raw source hashes and each underlying edit
are retained. Duplicate/unknown schema keys, missing source artifacts or invalid
bindings fail closed. Comparison revalidates bindings even for byte-identical
reports. Whitespace and every other scalar stay exact; ordinary report strings,
program literals and include payloads never receive this derived rule. Included
payload roles still win even for .lean/.llbc filenames.

This does not permit arbitrary hash-field normalization. A coherent changed
program literal remains a changed canonical source digest and fails, as does an
incorrect raw report digest or modified retained blob.

## Functional validation and remaining gates

`node --test tools/proof-workers/*.test.mjs` passed67/67 dummy/source tests at
preparation time, including final-status/resource/stream regressions. New cases cover exact nine-suite/model preservation, immutable
independent source counts, strict refusal names, raw-bound metadata, hash/length
forgery, duplicate keys, raw payloads, program literals, byte-identical forged
reports, unchanged whitespace and missing independently expected checks.

Root reviewed the source specification and final guards. The original serial
reference `unsigned-serial-audit-01` passed; report SHA256
`90ddde2140ccee93e7cc8b617324719abec5bb34b53b5e01354eb5306280c2f1`.
Selected two-worker `unsigned-selected-01` passed; its distinct report SHA256 is
`6464e896825ade9475ef49ec27270304ad6fb8411ffdf3e4d5d2c9a450c672f4`.
The exact comparison SHA256 is
`9bdae6bd9075f8e2144254e41c82b7169c763dee6759282c6acfe7cdd7c96ea1`.
These are unmeasured source-bound validations, not additional850 timing samples.

The unchanged full `tools/verify.py` outside Lake started at
2026-12-10T00:27:21.843Z and exited0 at2026-12-10T00:40:50.099Z. It includes both new browser
documents (18 total), LLBC require-wasm32 and TypeScript controls. The existing
pinned wasm32 target was already present (54 files); no provisioning was needed.
The prepared-import identity is
`a8f2808276be1604124994938e5c4acebdf76bb99956262b5220b0f15bba2f12`.
Optional downstream remainder context repair remains separate and unused.

The later main/restack CoreScalarJs model is absent from this exact historical
547 source. Nothing here claims its coverage.

The controller completed valid:true; status SHA256
`8ed09bbc3e121011c26a605be653474c289a0883b07cf8a4e2fd91266e408a42`.
The full gate log SHA256 is
`401840a4bb7770ea819972634305fe78484d11261a322f51df12722e1bd985eb`.
[The compact evidence index](evidence-summary.json) records distinct run hashes,
exact executed-tooling identity and separately read-verified raw archive hashes.
The full gate's individual children are not launcher-ledger traced;242 is the
count in each preceding strict proof-worker build, not a full-gate process count.
