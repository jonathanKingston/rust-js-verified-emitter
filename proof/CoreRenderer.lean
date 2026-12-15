import CoreHostResult

/- Model the checked renderer at the bounds of a DOM operation. State can
   include the entire call trace and a partially mutated DOM. The source
   checker separately establishes the identities of the calls, quiet releases
   and option fields. Oxc byte generation and Web IDL are tested separately. -/
namespace CoreRenderer
open CoreHostResult BrowserBoundary

inductive Stop where
  | panic
  | refused
  | threw (identity : Nat)

abbrev Answer (σ : Type) := Except Stop Unit × σ
abbrev Method (σ : Type) := σ → Observation × σ
abbrev Tail (σ : Type) := σ → Answer σ

def afterDone (lane : Lane Unit) (next : Tail σ) (state : σ) : Answer σ :=
  match lane with
  | .ok _ => next state
  | .err _ => (.error .panic, state)
  | .refused => (.error .refused, state)
  | .threw id => (.error (.threw id), state)

def checked (host : Method σ) (next : Tail σ) : Tail σ := fun state =>
  let (out, changed) := host state
  afterDone (enter .unit out) next changed

theorem focus_success_runs_scroll (focus : Method σ) (scroll : Tail σ)
    (before after : σ)
    (h : focus before = (.returned (.object [("ok", .unit)]), after)) :
    checked focus scroll before = scroll after := by
  unfold checked
  rw [h]
  rfl

theorem dom_error_stops_before_next (host : Method σ) (next : Tail σ)
    (before after : σ) (name : String)
    (h : host before = (.returned (.object [("err", .object [("name", .text name)])]), after)) :
    checked host next before = (.error .panic, after) := by
  unfold checked
  rw [h]
  rfl

theorem exception_stops_before_next (host : Method σ) (next : Tail σ)
    (before after : σ) (id : Nat) (h : host before = (.threw id, after)) :
    checked host next before = (.error (.threw id), after) := by
  unfold checked
  rw [h]
  rfl

theorem malformed_stops_before_next (host : Method σ) (next : Tail σ)
    (before after : σ) (ok err : Wire)
    (h : host before = (.returned (.object [("ok", ok), ("err", err)]), after)) :
    checked host next before = (.error .refused, after) := by
  unfold checked
  rw [h]
  rfl

def run (ops : List (Method σ)) (next : Tail σ) : Tail σ :=
  ops.foldr checked next

theorem ordered_composition (prefixOps suffixOps : List (Method σ)) (next : Tail σ) :
    run (prefixOps ++ suffixOps) next = run prefixOps (run suffixOps next) := by
  simp [run]

theorem first_error_skips_whole_suffix (before after : σ) (host : Method σ)
    (name : String) (suffixOps : List (Method σ)) (next : Tail σ)
    (h : host before = (.returned (.object [("err", .object [("name", .text name)])]), after)) :
    run (host :: suffixOps) next before = (.error .panic, after) :=
  dom_error_stops_before_next host (run suffixOps next) before after name h

/- A row is identified separately from its DOM node. The model is the
   successful cursor walk. An action list records ordering, including the
   sibling read before removal. No sortedness premise is needed for a single
   step, only the prefix actually skipped by the two comparisons. -/
structure Node where
  key : Nat
  handle : Nat

inductive Action where
  | next (handle : Nat)
  | remove (handle : Nat)
  | make (key : Nat)
  | append
  | insertBefore (handle : Nat)
  | updateNew
  | updateExisting (handle : Nat)

open Action

def advance (key : Nat) : List Node → List Action × List Node
  | [] => ([make key, append, updateNew], [])
  | node :: rest =>
    if node.key < key then
      let (events, remaining) := advance key rest
      (next node.handle :: remove node.handle :: events, remaining)
    else if key < node.key then
      ([make key, insertBefore node.handle, updateNew], node :: rest)
    else ([updateExisting node.handle, next node.handle], rest)

def skipped (stale : List Node) : List Action :=
  stale.flatMap fun node => [next node.handle, remove node.handle]

theorem skip_lower (key : Nat) (stale remaining : List Node)
    (h : ∀ node ∈ stale, node.key < key) :
    advance key (stale ++ remaining) =
      (skipped stale ++ (advance key remaining).1, (advance key remaining).2) := by
  induction stale with
  | nil => simp [skipped]
  | cons node tail ih =>
    have lt := h node (by simp)
    have smaller : ∀ n ∈ tail, n.key < key := fun n hn => h n (by simp [hn])
    simp [advance, lt, ih smaller, skipped]

theorem reuse_equal_handle (node : Node) (stale remaining : List Node)
    (h : ∀ n ∈ stale, n.key < node.key) :
    advance node.key (stale ++ node :: remaining) =
      (skipped stale ++ [updateExisting node.handle, next node.handle], remaining) := by
  rw [skip_lower _ _ _ h]
  simp [advance]

theorem insertion_preserves_cursor (key : Nat) (node : Node) (stale remaining : List Node)
    (h : ∀ n ∈ stale, n.key < key) (lt : key < node.key) :
    advance key (stale ++ node :: remaining) =
      (skipped stale ++ [make key, insertBefore node.handle, updateNew], node :: remaining) := by
  rw [skip_lower _ _ _ h]
  simp [advance, lt, Nat.not_lt.mpr (Nat.le_of_lt lt)]

theorem exhausted_appends (key : Nat) (stale : List Node)
    (h : ∀ n ∈ stale, n.key < key) :
    advance key stale = (skipped stale ++ [make key, append, updateNew], []) := by
  simpa [advance] using skip_lower key stale [] h

/- The primitive host returns a word. The optional helper wraps nonzero
   words before the ordinary Rust consumer matches the checked Result.
   The error lane is preserved until that match. -/
def optionMap : Lane U32 → Lane (Option U32)
  | .ok handle => .ok (if handle.val = 0 then none else some handle)
  | .err name => .err name
  | .threw e => .threw e
  | .refused => .refused

def found : Lane (Option U32) → LookupOutcome
  | .ok (some handle) => .returned handle.val
  | .ok none | .err _ => .panic
  | .threw e => .threw e
  | .refused => .refused

theorem child_query_agrees_with_required (observation : Observation) :
    found (optionMap (enter .u32 observation)) = lookup true observation := by
  unfold lookup
  cases enter .u32 observation with
  | ok handle =>
    by_cases absent : handle.val = 0 <;> simp [optionMap, found, absent]
  | err => rfl
  | threw => rfl
  | refused => rfl

/- A source-level continuation consumes a decoded Rust Result. The target
   dispatches on the checked host lanes. Both keep the post-call state. -/
def sourceDone (out : Observation) (next : Tail σ) (s : σ) : Answer σ :=
  match out with
  | .threw id => (.error (.threw id), s)
  | .returned wire =>
    match decode (.result .unit) wire with
    | some (.ok _) => next s
    | some (.error _) => (.error .panic, s)
    | none => (.error .refused, s)

theorem done_agrees_after_decode (out : Observation) (next : Tail σ) (s : σ) :
    afterDone (enter .unit out) next s = sourceDone out next s := by
  cases out with
  | threw => rfl
  | returned wire =>
    simp only [enter, sourceDone]
    cases decode (.result .unit) wire with
    | none => rfl
    | some result => cases result <;> rfl

#print axioms child_query_agrees_with_required
#print axioms done_agrees_after_decode
#print axioms focus_success_runs_scroll
#print axioms dom_error_stops_before_next
#print axioms exception_stops_before_next
#print axioms malformed_stops_before_next
#print axioms ordered_composition
#print axioms first_error_skips_whole_suffix
#print axioms skip_lower
#print axioms reuse_equal_handle
#print axioms insertion_preserves_cursor
#print axioms exhausted_appends
end CoreRenderer
