import Aeneas

/- A state-encoding bridge for the actual pinned Aeneas loop combinator.
No termination measure, bounded unrolling, native oracle or custom axiom is used.
This lemma does not by itself establish that an emitted step tree or Core CFG
satisfies its commuting-step premise. -/
set_option Aeneas.customDoElab false
namespace AeneasLoopState
open Aeneas Aeneas.Std Lean.Order Lean.Order.PartialOrder

private theorem bind_le {A B : Type} (value : Result A) (f g : A → Result B)
    (bound : ∀ x, f x ⊑ g x) :
    Aeneas.Std.bind value f ⊑ Aeneas.Std.bind value g := by
  exact (Aeneas.Std.bind_mono (fun _ : A → Result B => value) (fun k => k)
    (fun _ _ _ => rel_refl) (fun _ _ h => h)) f g bound

private theorem admissible_bound {A B R : Type} (index : A → B) (bound : A → Result R) :
    admissible (fun f : B → Result R => ∀ x, f (index x) ⊑ bound x) := by
  apply admissible_pi
  intro x
  apply admissible_apply (fun _ value => value ⊑ bound x) (index x)
  intro c hc h
  exact csup_le hc h

def mapState {A B R : Type} (encode : A → B) : ControlFlow A R → ControlFlow B R
  | .cont next => .cont (encode next)
  | .done result => .done result

/-- Changing the representation of loop state preserves the actual Aeneas loop
when each step commutes with that representation. The encoding need not be
surjective: no behavior at invalid target states is assumed or observed. -/
theorem state_encoding {A B R : Type} (encode : A → B)
    (source : A → Result (ControlFlow A R))
    (target : B → Result (ControlFlow B R))
    (step : ∀ x, target (encode x) = Aeneas.Std.bind (source x)
      (fun outcome => .ok (mapState encode outcome)))
    (initial : A) :
    loop target (encode initial) = loop source initial := by
  apply rel_antisymm
  · have all : ∀ x, loop target (encode x) ⊑ loop source x := by
      apply loop.fixpoint_induct target
        (fun f => ∀ x, f (encode x) ⊑ loop source x)
        (admissible_bound encode (loop source))
      intro approx ih x
      dsimp only
      conv_rhs => rw [loop.eq_def]
      rw [step x]
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      apply bind_le
      intro outcome
      cases outcome with
      | cont next => exact ih next
      | done result => exact rel_refl
    exact all initial
  · have all : ∀ x, loop source x ⊑ loop target (encode x) := by
      apply loop.fixpoint_induct source
        (fun f => ∀ x, f x ⊑ loop target (encode x))
        (admissible_bound id (fun x => loop target (encode x)))
      intro approx ih x
      dsimp only
      conv_rhs => rw [loop.eq_def, step x]
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      apply bind_le
      intro outcome
      cases outcome with
      | cont next => exact ih next
      | done result => exact rel_refl
    exact all initial

#print axioms state_encoding
end AeneasLoopState
