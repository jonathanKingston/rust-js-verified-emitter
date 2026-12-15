import Std

/-! The public indexed-update wrapper after source validation. A boundary
check may read live objects, mutate state or throw. The worker is abstract.
This proves the call protocol, not the worker's loop, the validator, or Oxc. -/
namespace IndexedForward

variable {S E R : Type}
abbrev Guard (S E R : Type) := R → UInt32 → S → S × Except E Unit
abbrev Worker (S E R : Type) := R → UInt32 → Bool → S → S × Except E Bool

variable (check : Guard S E R) (worker : Worker S E R)
variable (receiver : R) (key : UInt32) (mode : Bool) (initial : S)

def run : Guard S E R → Worker S E R → R → UInt32 → Bool → S → S × Except E Bool :=
  fun guard step r k literal s =>
    match guard r k s with
    | (next, .error failure) => (next, .error failure)
    | (next, .ok ()) => step r k literal next

theorem rejected (next : S) (failure : E)
    (bad : check receiver key initial = (next, .error failure)) :
    run check worker receiver key mode initial = (next, .error failure) := by
  simp [run, bad]

theorem forwarded (next : S)
    (ready : check receiver key initial = (next, .ok ())) :
    run check worker receiver key mode initial = worker receiver key mode next := by
  simp [run, ready]

theorem exception_after_write (ready done : S) (failure : E)
    (valid : check receiver key initial = (ready, .ok ()))
    (failed : worker receiver key mode ready = (done, .error failure)) :
    run check worker receiver key mode initial = (done, .error failure) := by
  rw [forwarded check worker receiver key mode initial ready valid, failed]

#print axioms rejected
#print axioms forwarded
#print axioms exception_after_write

end IndexedForward
