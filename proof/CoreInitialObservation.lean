import LlbcDelegatedSave

/- A snapshot may be used before publication when the state is owned
   and its projections stay stable throughout the call. The host trace
   can change at any step. The ordinary live caller has neither premise.
   The concrete object codec and the proof of ownership at the LLBC site
   are outside this normalized model. -/
namespace CoreInitialObservation
open LlbcDelegatedSave

variable {S M D E R : Type}

def fresh (readModel : R → M) (readEditing : R → D) (r : R)
    (save : M → Step S E Unit) (render : M → D → Step S E Unit) : Ops S M D E where
  model s := (s, .ok (readModel r))
  editing s := (s, .ok (readEditing r))
  save := save
  render := render

theorem beforePublication (ops : Ops S M D E)
    (readModel : R → M) (readEditing : R → D) (snapshot : R)
    (modelStable : ∀ s, ops.model s = (s, .ok (readModel snapshot)))
    (editingStable : ∀ s, ops.editing s = (s, .ok (readEditing snapshot)))
    (flag : Bool) (s : S) :
    source ops flag s =
      blocks (fresh readModel readEditing snapshot ops.save ops.render) flag s := by
  have h : ops = fresh readModel readEditing snapshot ops.save ops.render := by
    cases ops
    simp only [fresh, Ops.mk.injEq]
    exact ⟨funext modelStable, funext editingStable, trivial, trivial⟩
  exact (same_schedule ops flag s).trans (congrArg (fun x => blocks x flag s) h)

theorem firstDraw (readModel : R → M) (readEditing : R → D) (snapshot : R)
    (save : M → Step S E Unit) (render : M → D → Step S E Unit) (s : S) :
    blocks (fresh readModel readEditing snapshot save render) false s =
      render (readModel snapshot) (readEditing snapshot) s := rfl

-- A write or a getter after publication can invalidate a cached snapshot.
theorem liveCounterexample :
    ∃ ops : Ops Nat Nat Unit Unit, ∃ snap : Nat,
      source ops true 0 ≠
        blocks (fresh id (fun _ => ()) snap ops.save ops.render) true 0 := by
  let ops : Ops Nat Nat Unit Unit := {
    model := fun s => (s, .ok s)
    editing := fun s => (s, .ok ())
    save := fun _ s => (s+1, .ok ())
    render := fun m _ _ => (m, .ok ())
  }
  exact ⟨ops, 0, fun h => Nat.one_ne_zero (congrArg Prod.fst h)⟩

end CoreInitialObservation
