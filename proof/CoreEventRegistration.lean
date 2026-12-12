import Std

/- A registration site passes the identity of a private handler to a scoped
   host. The module gives each target one symbol. The host owns the mapping
   to handles and may throw. This model assumes a faithful symbol assignment
   and matching single host steps. It does not prove Oxc code generation,
   the JavaScript event loop, Charon extraction, or the App layout. -/
namespace CoreEventRegistration

variable {Target Symbol State Handle Error : Type}

theorem same_identity (symbol : Target → Symbol)
    (unique : ∀ a b, symbol a = symbol b → a = b) (a b : Target) :
    symbol a = symbol b ↔ a = b :=
  ⟨unique a b, fun same => congrArg symbol same⟩

-- The failure branch keeps all host effects and all prior handles.
def run (bind : State → Target → State × Except Error Handle)
    (s : State) (done : List Handle) :
    List Target → State × List Handle × Option Error
  | [] => (s, done, none)
  | t :: rest =>
      match bind s t with
      | (next, .error e) => (next, done, some e)
      | (next, .ok h) => run bind next (h :: done) rest

theorem agree (symbol : Target → Symbol)
    (reference : State → Target → State × Except Error Handle)
    (generated : State → Symbol → State × Except Error Handle)
    (step : ∀ s t, generated s (symbol t) = reference s t)
    (s : State) (done : List Handle) (sites : List Target) :
    run generated s done (sites.map symbol) = run reference s done sites := by
  induction sites generalizing s done with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, run, step]
      obtain ⟨next, out⟩ := reference s t
      cases out with
      | error => rfl
      | ok => exact ih _ _

theorem stop_on_throw (bind : State → Target → State × Except Error Handle)
    (s next : State) (done : List Handle) (t : Target) (rest : List Target) (e : Error)
    (failed : bind s t = (next, .error e)) :
    run bind s done (t :: rest) = (next, done, some e) := by
  simp [run, failed]

end CoreEventRegistration

#print axioms CoreEventRegistration.same_identity
#print axioms CoreEventRegistration.agree
#print axioms CoreEventRegistration.stop_on_throw
