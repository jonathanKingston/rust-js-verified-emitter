import AeneasVectorWriteback

set_option Aeneas.customDoElab false

namespace AeneasCapturedIndex
open Aeneas.Std

/-- First-order substitute for a vector-index loan whose closure is consumed
    in the checked continuation. This theorem concerns owned functional values. -/
theorem eliminate_closure (items : alloc.vec.Vec α) (index : Usize)
    (body : α → (α → alloc.vec.Vec α) → Result β) :
    Aeneas.Std.bind (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) items index)
        (Aeneas.Std.uncurry body) =
      Aeneas.Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) items index)
        (fun row => body row (fun updated => items.set index updated)) := by
  simp only [alloc.vec.Vec.index_mut_slice_index, alloc.vec.Vec.index_mut_usize,
    alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  cases items[index]? <;> simp [Aeneas.Std.uncurry]

open Lean Meta in
/-- Before using `eliminate_closure` as a first-order adapter, validate the
    structural conditions that keep its substituted closure out of the IR. -/
def requireSingleSite (source : Name) (shape : AeneasVectorWriteback.Shape)
    (interveningBinds : Nat) : MetaM Unit := do
  let actual ← AeneasVectorWriteback.check source shape
  unless actual == interveningBinds do
    throwError "captured index has {actual} intervening binds, expected {interveningBinds}"

-- An already checked source mutation can be observed before an increment
-- fails. Applying the functional replacement to a JS array at its pure
-- Aeneas continuation point would move that public store after this failure.
abbrev Effect (σ ε α : Type) := σ → Except ε α × σ

def liveBeforeNext (update : Effect σ ε Unit) (next : σ → Except ε α)
    (state : σ) : Except ε α × σ :=
  match update state with
  | (.error error, updated) => (.error error, updated)
  | (.ok (), updated) => (next updated, updated)

theorem live_increment_failure_keeps_store (update : Effect σ ε Unit) (next : σ → Except ε α)
    (before after : σ) (error : ε) (stored : update before = (.ok (), after))
    (incrementFailed : next after = .error error) :
    liveBeforeNext update next before = (.error error, after) := by
  simp [liveBeforeNext, stored, incrementFailed]

theorem live_setter_failure_keeps_error (update : Effect σ ε Unit) (next : σ → Except ε α)
    (before after : σ) (error : ε) (failed : update before = (.error error, after)) :
    liveBeforeNext update next before = (.error error, after) := by
  simp [liveBeforeNext, failed]

#print axioms eliminate_closure
#print axioms live_increment_failure_keeps_store
#print axioms live_setter_failure_keeps_error

end AeneasCapturedIndex
