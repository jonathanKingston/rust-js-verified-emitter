# Compiler roadmap

Keep Charon LLBC as the compiler input, emit JavaScript ES modules directly, and
retain Charon → Aeneas → Lean for properties of Rust programs. Work through the
following milestones in small PRs, starting with the first unfinished one. Every
PR records the Rust constructs accepted, behavior proved in Lean, behavior tested,
and rejected cases; `.github/PULL_REQUEST_TEMPLATE.md` supplies those fields.

## Delivery order and landed baseline

The current baseline includes verified scalar expression emission, Aeneas counter
bounds proofs, and counter-specific JavaScript translation validation. The latter
checks one complete counter AST under an abstract target semantics; it does not
prove the generic LLBC operation-to-JavaScript mapping.

| Milestone | Status and scope | Acceptance check |
| --- | --- | --- |
| **1. Reproducible CI** | This PR adds the clean Linux verification workflow and pinned setup in `CI.md`; confirm its check on the PR. Accepted Rust subset and semantic theorems are unchanged. | Clean checkout installs pinned toolchains, runs every existing proof/test including translation-validation mutations, and reproduces tracked proof artifacts. |
| **2. Verify the real compiler mapping** | Pending. Start with checked `u32` addition: prove the supported LLBC addition operation selects the verified JS addition operation, and constrain the actual emitter with the checked mapping. | Routing addition to subtraction fails a build check. Document Charon output and JS runtime assumptions. Keep the existing counter certificate and full suite. |
| **3. Scalars and branching** | Pending. Start with equality, short-circuit Booleans, and integer `match`. Define evaluation order, integer width, overflow, and panic behavior before further arithmetic. | Native/JS fixtures for each case; extend emission proofs as the verified subset grows. |
| **4. Streaming Markdown scanner** | Pending. Drive loops, `break`, `continue`, borrowed byte slices, and checked indexing from the scanner workload. Add enum state, `Option`, and `Result` only when needed. | Compare native and JS output over varied chunk boundaries, then prove a parser state invariant through Aeneas. |
| **5. Text, collections, and browser bindings** | Pending until the workload needs them. Specify UTF-8 byte offsets and ownership for used `String`/`Vec` operations. Prototype a small Rust DOM binding crate with nullable results and listener cleanup. | Unicode and ownership-sensitive fixtures; Chromium exercises DOM bindings alongside an npm import. |

## Syntax progression within the later milestones

Rust already parses and type-checks the source. The table below preserves the
planned constructs and tests; none of these later features is added by the CI PR.

| Milestone | Rust examples | Behaviour to implement | Acceptance check |
| --- | --- | --- | --- |
| **Current subset** | `if n < 10 { n + 1 } else { n }`, `Counter { count }`, `counter.update(true)` | Boolean branches, checked `u32` addition and subtraction, scalar fields, direct calls, a local mutable record borrow, fixed `u32` array indexing, literal panics and mapped host calls. | Counter proof, 30 native/JS comparisons per entry point, browser DOM and npm test, panic recovery, unsupported remainder rejection. |
| **1. Branching and scalar operations** | `match mode { 0 => 1, 1 => 2, _ => 3 }`, `x == y`, `x % 3`, `x.wrapping_add(y)` | Integer switches, short-circuit booleans, bit operations and arithmetic with explicit width and overflow mode. Preserve evaluation order. | Table-driven native/JS comparisons for divide by zero, signed limits, shifts, overflow, and both switch fallbacks. |
| **2. Loops and borrowed input** | `while i < bytes.len()`, `break`, `continue`, `bytes[i]`, `&bytes[start..end]` | Emit structured LLBC loops, labelled jumps, lengths, checked indexing and borrowed byte slices. Preserve aliasing for every accepted operation. | Port a streaming Markdown scanner that walks byte chunks. Replay whole inputs and varied chunk boundaries against native Rust. |
| **3. Domain state and error handling** | `enum Phase { Text, Fence(u32) }`, `if let Some(x) = token`, `input.parse_result()?` | Tagged values, field projection after a match, tuples, nested patterns, `Option` and `Result`. Lower concrete instances first. | Compile a parser state transition with several variants, compare native and browser output, and prove a real invariant on the extracted state. |
| **4. Text and allocation** | `&str`, `String::push_str`, `Vec::push`, `text.as_bytes()` | Specify UTF-8 byte positions and string boundaries. Add the collection operations the parser uses, then define clone, move and drop behaviour for supported values. | Unicode, split UTF-8 sequences, end-of-input flushing, overlapping borrows and alias-sensitive differential fixtures. |
| **5. Browser and npm interfaces** | `element.set_text_content(text)`, listener registration, an imported library call returning a structured value | Typed host signatures, nullable values, receiver calls, callback lifetime and generated bindings for selected Web IDL interfaces. | Use generated bindings with a real DOM element and npm library. Test missing elements, event removal and thrown JS errors. |
| **Later, once workloads need them** | `fn f<T: Trait>(...)`, closures, `dyn Trait`, `async fn` | Decide monomorphisation, captures, dispatch and async scheduling based on concrete code. | A representative workload for each feature with native/JS parity, plus compiler errors for unsupported cases. |

Prefer the next feature the Markdown slice actually needs. Borrowed byte scanning
can precede the full text model. Until their semantics are defined and tested,
keep general raw pointers, Rust unwinding, threads, and broad `std` support outside
the accepted subset. Broader trait, async, and standard-library support must be
justified by a concrete workload.
