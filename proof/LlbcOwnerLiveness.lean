import Std
/- Source marker/epoch model only. Core deliberately retains its heap. This is
not Core deallocation, LLBC metadata/TypeFact or native JS preservation. -/
namespace LlbcOwnerLiveness
structure Capture where
  owner : Nat
  epoch : Nat
abbrev Active := Nat → Option Nat
def alive (active : Active) (capture : Capture) : Prop :=
  active capture.owner = some capture.epoch
def set (active : Active) (owner : Nat) (value : Option Nat) : Active :=
  fun index => if index = owner then value else active index
 theorem end_invalidates (active : Active) (capture : Capture) :
    ¬ alive (set active capture.owner none) capture := by
  simp [alive, set]
 theorem fresh_epoch_does_not_revive (active : Active) (capture : Capture)
    (fresh : Nat) (different : fresh ≠ capture.epoch) :
    ¬ alive (set active capture.owner (some fresh)) capture := by
  simpa [alive, set] using different
 theorem unrelated_owner_unchanged (active : Active) (capture : Capture)
    (other : Nat) (different : capture.owner ≠ other) (value : Option Nat) :
    alive (set active other value) capture ↔ alive active capture := by
  simp [alive, set, different]
end LlbcOwnerLiveness
#print axioms LlbcOwnerLiveness.end_invalidates
#print axioms LlbcOwnerLiveness.fresh_epoch_does_not_revive
#print axioms LlbcOwnerLiveness.unrelated_owner_unchanged
#eval IO.println "LLBC OWNER LIVENESS MODEL COMPLETE"
