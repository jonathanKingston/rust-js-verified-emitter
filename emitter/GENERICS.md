# Generics and traits in the default emitter

The default emitter compiles generic Rust functions and trait calls by
**monomorphisation with static dispatch**. `emitter/src/monomorphise.rs` rewrites
the Charon LLBC before the emitter decodes it, so every function the emitter sees
is monomorphic and every call names a concrete function.

## Design

- **Where it happens.** In the emitter, over the same generic LLBC that Aeneas
  extracts to Lean, rather than with Charon's `--monomorphize`. One extraction then
  serves both the emitted JS and the proofs, and the proofs can quantify over
  trait instances. (Charon's pass also does not support `dyn Trait`, which is the
  next step here.)
- **Instances.** Starting from every local monomorphic function, each call to a
  local generic function becomes a call to a fresh private declaration: the callee
  with its type parameters and trait clauses substituted. Instances are keyed by
  callee and arguments with lifetimes erased, so each `(function, arguments)` pair
  is emitted once, and generic recursion reuses its own instance. A cap of 512
  instances stops polymorphic recursion. Generic originals are not emitted.
- **Static dispatch.** A trait method call names a trait reference. Once the
  clause is substituted, the reference is a source impl (`TraitImpl`), and the call
  becomes a direct call to that impl's method. This covers required methods,
  inherited default methods (instantiated with `Self` and the impl), overriding
  methods, methods with their own type parameters, associated functions without
  `self`, and supertrait methods (`ParentClause`, resolved through the impl's
  implied trait references).
- **Generic structs.** After functions are instantiated, every reference to a
  local generic struct in an emitted signature or body is replaced by a
  monomorphic copy of the struct, one per argument list, with its field types
  substituted. The copies keep the struct's name and fields, so JS records and
  declarations are unchanged in shape.
- **Shared borrows of records.** `&self` receivers need `&record` and `&*reference`
  reborrows. These pass the JS object. The accepted record fields have no interior
  mutability, so no write can be observed through the borrow.
- **What JS cannot tell apart.** Values keep their existing representations, so
  instances differ only where Rust semantics differ, for example checked `u32`
  versus `i32` arithmetic. Identical instances, such as `pick::<u32>` and
  `pick::<bool>`, are not yet merged.

## Accepted

- Private generic functions over the existing value types (`u32`, `i32`, `f64`,
  `bool`, records), with trait bounds from local traits.
- Local traits and impls as listed above, called through bounds or directly,
  including generic impls such as `impl<T: Size + Copy> Shape for Tile<T>` and
  local traits implemented for primitive types.
- Generic structs whose substituted fields are accepted record field types,
  including as public results.

## Refused, with a compiler error

- A public generic function: `public generic functions cannot be exported; export
  a monomorphic wrapper`.
- Const generics: `const generics are outside the subset`.
- `dyn Trait`: `dyn Trait is outside the subset` (planned: vtables as JS objects).
- A trait call that does not resolve to a source impl, such as a built-in or
  standard-library impl, inside an instance.
- Generic enums, and generic structs whose substituted fields are not accepted
  record field types (for example a nested record), are refused by record
  admission as before.

## Checks

- `tools/generics.rs` is compiled to JS and compared with native Rust by
  `tools/generics.mjs` (`python3 tools/validate.py generics`).
- `tools/generic_export.rs`, `tools/const_generic.rs` and `tools/dyn_trait.rs`
  check the refusals.
- `proof/GenericsDispatch.lean` proves, over the Aeneas extraction of
  `tools/generics.rs`, that instance passing reduces to the same direct impl calls
  the emitter generates, including inherited defaults, overrides, supertraits and
  method-level generics. It also proves `pick` independent of its instance, the
  value and overflow bound of `square_total`, and, for every `Shape` instance, the
  result of the generically recursive `repeat`.
