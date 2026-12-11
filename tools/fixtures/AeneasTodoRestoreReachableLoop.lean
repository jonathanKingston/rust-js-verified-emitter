import AeneasFunctionalLoops

set_option Aeneas.customDoElab false

open Aeneas.Std Lean.Order Lean.Order.PartialOrder AeneasLoopResult

/-- A closed source loop with ordinary success or failure can justify its
target step only on states reachable from its particular initializer. -/
theorem reachable_loop_encoding {A B R S : Type} (safe : A → Prop)
    (state : A → B) (encode : R → S) (decode : S → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r)
    (sound : ∀ s r, decode s = some r → encode r = s)
    (source : A → Result (ControlFlow A R))
    (target : B → Result (ControlFlow B S))
    (step : ∀ x, safe x → target (state x) = Aeneas.Std.bind (source x)
      (fun outcome => .ok (mapControl state encode outcome)))
    (outcome : ∀ x, safe x → (∃ e, source x = .fail e) ∨
      (∃ value, source x = .ok (.done value)) ∨
      (∃ next, source x = .ok (.cont next) ∧ safe next))
    (initial : A) (initialSafe : safe initial) :
    loop target (state initial) = mapResult encode (loop source initial) := by
  apply rel_antisymm
  · have all : ∀ x : Subtype safe, loop target (state x) ⊑ mapResult encode (loop source x) := by
      apply loop.fixpoint_induct target
        (fun f => ∀ x : Subtype safe, f (state x) ⊑ mapResult encode (loop source x))
      · apply admissible_pi
        intro x
        apply admissible_apply (fun _ v => v ⊑ mapResult encode (loop source x)) (state x)
        intro c hc h
        exact csup_le hc h
      intro approx ih x
      dsimp only
      conv_rhs => unfold mapResult; rw [loop.eq_def]
      rw [step x x.property]
      rcases outcome x x.property with ⟨e, h⟩ | ⟨r, h⟩ | ⟨next, h, valid⟩
      · simp only [h, bind_fail]
        exact rel_refl
      · simp only [h, bind_ok, mapControl]
        exact rel_refl
      · simpa only [h, bind_ok, mapControl, mapResult] using ih ⟨next, valid⟩
    exact all ⟨initial, initialSafe⟩
  · have all : ∀ x : Subtype safe, mapResult encode (loop source x) ⊑ loop target (state x) := by
      apply loop.fixpoint_induct source
        (fun f => ∀ x : Subtype safe, mapResult encode (f x) ⊑ loop target (state x))
      · apply admissible_pi
        intro x
        apply admissible_apply (fun _ v => mapResult encode v ⊑ loop target (state x)) x.val
        intro c hc h
        apply (representation_adjoint encode decode roundtrip sound _ _).mpr
        apply csup_le hc
        intro v hv
        exact (representation_adjoint encode decode roundtrip sound _ _).mp (h v hv)
      intro approx ih x
      dsimp only
      conv_rhs => rw [loop.eq_def, step x x.property]
      rcases outcome x x.property with ⟨e, h⟩ | ⟨r, h⟩ | ⟨next, h, valid⟩
      · simp only [h, mapResult, bind_fail]
        exact rel_refl
      · simp only [h, mapResult, bind_ok, mapControl]
        exact rel_refl
      · simpa only [h, bind_ok, mapControl, mapResult] using ih ⟨next, valid⟩
    exact all ⟨initial, initialSafe⟩

#print axioms reachable_loop_encoding
