import Std

/- Source identity model for LlbcCallbackTargets. The Rust checks supply
   canonical signatures (after binding the mutable state region), checked
   local lifetimes, a list of copy/move edges, and an authorized host input.
   A port is a declaration with a particular argument index. This model
   does not verify the decoder, effects of surrounding statements or JS. -/
namespace LlbcCallbackTargets

structure Signature where
  state : Nat
  payload : List Nat
  deriving DecidableEq

structure Port where
  declaration : Nat
  argument : Nat
  deriving DecidableEq

structure Edge where
  reads : Port
  pointer : Signature
  sends : Port

structure Item where
  constant : Nat
  binder : Nat
  target : Signature
  cast : Signature

-- The same helper can be checked for several distinct incoming items.
def forward (host : Port) (sig : Signature) (target : Nat) (atPort : Port) :
    List Edge → Option Nat
  | [] => if atPort = host then some target else none
  | edge :: rest =>
      if edge.reads = atPort ∧ edge.pointer = sig then
        forward host sig target edge.sends rest
      else none

def connected (host : Port) (sig : Signature) (atPort : Port) : List Edge → Prop
  | [] => atPort = host
  | edge :: rest =>
      edge.reads = atPort ∧ edge.pointer = sig ∧ connected host sig edge.sends rest

theorem forward_exact (host atPort : Port) (sig : Signature) (target seen : Nat)
    (edges : List Edge) :
    forward host sig target atPort edges = some seen ↔
      connected host sig atPort edges ∧ target = seen := by
  induction edges generalizing atPort with
  | nil => simp [forward, connected]
  | cons edge rest ih =>
      simp [forward, connected, ih, and_assoc]

def resolve (item : Item) (host start : Port) (authorized : Signature) (edges : List Edge) :
    Option Nat :=
  if item.constant = item.binder ∧ item.target = item.cast ∧ item.cast = authorized then
    forward host authorized item.constant start edges
  else none

theorem resolve_exact (item : Item) (host start : Port) (authorized : Signature)
    (edges : List Edge) (seen : Nat) :
    resolve item host start authorized edges = some seen ↔
      item.constant = item.binder ∧ item.target = item.cast ∧ item.cast = authorized ∧
      connected host authorized start edges ∧ item.constant = seen := by
  simp [resolve, forward_exact, and_assoc]

theorem wrong_state_refused (item : Item) (host start : Port) (authorized : Signature)
    (edges : List Edge) (wrong : item.target.state ≠ authorized.state) :
    resolve item host start authorized edges = none := by
  unfold resolve
  split
  · next h => exact False.elim (wrong (congrArg Signature.state (h.2.1.trans h.2.2)))
  · rfl

-- This observation models just the final host call. An exception on that
-- edge cannot become a successful handle by forwarding through more helpers.
theorem keeps_host_exception (item : Item) (host start : Port) (authorized : Signature)
    (edges : List Edge) (f : Nat → Except Error Handle) (exception : Error)
    (ok : resolve item host start authorized edges = some seen)
    (threw : f item.constant = .error exception) :
    (resolve item host start authorized edges).map f = some (.error exception) := by
  have same := ((resolve_exact _ _ _ _ _ _).mp ok).2.2.2.2
  rw [ok, ← same, Option.map_some, threw]

end LlbcCallbackTargets

#print axioms LlbcCallbackTargets.forward_exact
#print axioms LlbcCallbackTargets.resolve_exact
#print axioms LlbcCallbackTargets.wrong_state_refused
#print axioms LlbcCallbackTargets.keeps_host_exception
