# Prepared typed host-boundary witnesses

`llbc_host_capabilities::resolve` is a metadata-only library analysis. It emits no
Core/JavaScript, does not enter either compiler's call admission, and does not
make TodoMVC `mount` compile. Its diagnostic example accepts LLBC and an authorized
**generated** BrowserBoundary bindings file, returning resolved declarations and
schema witnesses. Target module/export mapping remains outside Core semantics.

The table is the authority input, not a signature inferred from a Rust function
name. The resolver checks local extern/Normal/Unlinked declarations, safe
nonvariadic Rust ABI, exact readonly region binders, structural parameter/result
schemas and authorized import identities. It preserves source nominal IDs and
whether a parameter is borrowed. The legacy decoder discards `Type::Ref` regions;
this analysis therefore checks the original signature JSON rather than assuming
the typed decoder retained them. It does not validate call-site region
instantiation, lifetime/borrow validity or source cleanup effects.

Schemas use existing checked String/Vec declaration selectors and the shared
`llbc::option_schema` helper. The latter independently checks the one standard
Option identity and instantiated payload; its standalone helper commit is
`1ba0253`. Root's source-admission descendant strengthens its language/diagnostic
item provenance; this branch will inherit that change rather than duplicate it.
Local records require named fields, finite closed shapes and no aliases. Record
names and producer IDs are not whitelisted. `dom_read_json` resolves to the actual
`text -> ?{version:u32,next_id:u32,tasks:[{id:u32,completed:bool,title:text}]}`
contract, with source Snapshot/Option/Vec/String identities retained.

This is not an executable capability or a result codec. The planned Core HostCall
is ordered and may produce typed host failure separately from Rust traps.
Normal `None` from the existing checked wrapper is a normal value; a later Core
integrity failure must not be normalized into None. Wire alias/ownership,
observable property reads, exception order and exact source/target mapping still
require integration review. In particular the resolver adds no JavaScript
normalization reads or copies. Whole-source/dead-code admission, explicit raw
header presence checks, call/cleanup validation and public ABI checks remain
mandatory at the eventual compiler entry point.

`fixtures/host-capabilities` contains exact declaration-only excerpts and a
retained Lean-generated table with hashes/provenance. Tests bind all 28 actual
foreign declarations and mutate symbol, ABI, binders, schema, nominal/Option
metadata and table mappings. These are source metadata controls, not new Rust
extraction, native execution or formal preservation evidence.
