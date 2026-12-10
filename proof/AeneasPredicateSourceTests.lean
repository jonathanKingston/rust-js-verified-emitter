import Aeneas
/- Handwritten functional-source fixtures, not generated Rust extraction. They
exercise normalization forms which the pinned extractor may spell differently. -/
set_option Aeneas.customDoElab false
open Aeneas Aeneas.Std
namespace PredicateSource

def predicate (a b : Bool) : Result U32 := do
  massert (a = true ∨ b = true)
  if !(a && b) then .ok 1#u32 else .ok 2#u32

def proposition (a b : Bool) : Result Unit := do
  massert (a = true ∧ b = true)
  .ok ()
end PredicateSource
