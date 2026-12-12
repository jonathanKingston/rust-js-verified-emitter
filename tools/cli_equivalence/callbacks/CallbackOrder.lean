import ScalarEmitter

/- A local model of the admitted post-guard schedule. A state may include an
observer log, reentrant updates and the identities retained by a host. Effects
return their resulting state even when they throw. This is not an LLBC decoder
or a theorem about arbitrary JS, getters, Oxc printing or the FFI. -/
namespace CallbackOrder

inductive Stop where
  | overflow | setter | event | success
  deriving DecidableEq

variable {S T H : Type}

/-- Supplying no observer represents a unary timer. Each invocation takes its
own state. The event observer receives the *post-store* state. -/
structure Action (S : Type) where
  count : S → Nat
  increment : Nat
  store : S → Nat → S × Bool
  event : Option (S → S × Option Nat)
  remember : S → Nat → S × Bool

def afterStore (a : Action S) (s : S) : S × Stop :=
  match a.event with
  | none => (s, .success)
  | some read =>
    match read s with
    | (s', none) => (s', .event)
    | (s', some raw) =>
      let (s'', ok) := a.remember s' raw
      (s'', if ok then .success else .setter)

def dispatch (add : Nat → Nat → Option Nat) (a : Action S) (s : S) : S × Stop :=
  match add (a.count s) a.increment with
  | none => (s, .overflow)
  | some next =>
    match a.store s next with
    | (s', false) => (s', .setter)
    | (s', true) => afterStore a s'

open ScalarEmitter

theorem same_order (a : Action S) (s : S) :
    dispatch hostAdd a s = dispatch sourceAdd a s := by
  simp only [dispatch, add_agrees]

theorem overflow_stops (a : Action S) (s : S) (large : limit ≤ a.count s + a.increment) :
    dispatch hostAdd a s = (s, .overflow) := by
  rw [same_order]
  simp [dispatch, sourceAdd, Nat.not_lt.mpr large]

theorem late_throw (a : Action S) (s committed final : S)
    (read : S → S × Option Nat) (event : a.event = some read)
    (fits : a.count s + a.increment < limit)
    (write : a.store s (a.count s + a.increment) = (committed, true))
    (throws : read committed = (final, none)) :
    dispatch hostAdd a s = (final, .event) := by
  rw [same_order]
  simp [dispatch, sourceAdd, fits, write, afterStore, event, throws]

/-- A host transition may return an already-issued handle. On failure it
retains its own effects but there is no returned application. -/
def collect (register : S → T → S × Option H) (s : S) : List T → S × Option (List H)
  | [] => (s, some [])
  | target :: rest =>
    match register s target with
    | (s', none) => (s', none)
    | (s', some h) =>
      let (final, handles) := collect register s' rest
      (final, handles.map (h :: ·))

def appendHandles (register : S → T → S × Option H) (s : S) (acc : List H) :
    List T → S × Option (List H)
  | [] => (s, some acc)
  | target :: rest =>
    match register s target with
    | (s', none) => (s', none)
    | (s', some h) => appendHandles register s' (acc ++ [h]) rest

theorem append_preserves_order (register : S → T → S × Option H) (s : S)
    (acc : List H) (targets : List T) :
    appendHandles register s acc targets =
      ((collect register s targets).1, (collect register s targets).2.map (acc ++ ·)) := by
  induction targets generalizing s acc with
  | nil => simp [appendHandles, collect]
  | cons head tail ih =>
    cases r : register s head with
    | mk s' h =>
      cases h with
      | none => simp [appendHandles, collect, r]
      | some handle =>
        simp only [appendHandles, collect, r, ih]
        cases collect register s' tail with
        | mk result handles => cases handles <;> simp

theorem fresh_registration (register : S → T → S × Option H) (s : S) (targets : List T) :
    appendHandles register s [] targets = collect register s targets := by
  rw [append_preserves_order]
  cases collect register s targets with
  | mk final handles => cases handles <;> simp

end CallbackOrder

#print axioms CallbackOrder.same_order
#print axioms CallbackOrder.overflow_stops
#print axioms CallbackOrder.late_throw
#print axioms CallbackOrder.append_preserves_order
#print axioms CallbackOrder.fresh_registration
