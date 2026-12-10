import AeneasLoopState

/- Result representation is a partial decoding pair, not an assumption that
all target values are valid source values. Invalid decoded returns map to the
order-theoretic bottom only inside this proof's adjoint; this is not a runtime
error policy or a compiler fallback. -/
set_option Aeneas.customDoElab false
namespace AeneasLoopResult
open Aeneas Aeneas.Std Lean.Order Lean.Order.PartialOrder

def mapResult {R S : Type} (encode : R → S) (value : Result R) : Result S :=
  Aeneas.Std.bind value (fun x => .ok (encode x))
def restore {R S : Type} (decode : S → Option R) (value : S) : Result R :=
  match decode value with | some x => .ok x | none => .div
def unmapResult {R S : Type} (decode : S → Option R) (value : Result S) : Result R :=
  Aeneas.Std.bind value (restore decode)

private theorem bind_le {A B : Type} (value : Result A) (f g : A → Result B)
    (bound : ∀ x, f x ⊑ g x) :
    Aeneas.Std.bind value f ⊑ Aeneas.Std.bind value g :=
  (Aeneas.Std.bind_mono (fun _ : A → Result B => value) (fun k => k)
    (fun _ _ _ => rel_refl) (fun _ _ h => h)) f g bound
unseal Aeneas.Std.Result in
private theorem div_le {R : Type} (value : Result R) : Result.div ⊑ value := by
  change (Aeneas.Data.Coinductive.ITree.div (E := RustEffect) (R := R)) ⊑ value
  rw [← Aeneas.Data.Coinductive.ITree.div_is_bot]
  exact bot_le value
private theorem map_mono {R S : Type} (encode : R → S) : monotone (mapResult encode) := by
  exact Aeneas.Std.bind_mono (fun value : Result R => value) (fun _ x => .ok (encode x))
    (fun _ _ h => h) (fun _ _ _ _ => rel_refl)
private theorem unmap_mono {R S : Type} (decode : S → Option R) : monotone (unmapResult decode) := by
  exact Aeneas.Std.bind_mono (fun value : Result S => value) (fun _ => restore decode)
    (fun _ _ h => h) (fun _ _ _ _ => rel_refl)

theorem unmap_map {R S : Type} (encode : R → S) (decode : S → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r) (value : Result R) :
    unmapResult decode (mapResult encode value) = value := by
  simp [unmapResult, mapResult, restore, Aeneas.Std.bind_assoc, roundtrip]

theorem map_unmap_le {R S : Type} (encode : R → S) (decode : S → Option R)
    (sound : ∀ s r, decode s = some r → encode r = s) (value : Result S) :
    mapResult encode (unmapResult decode value) ⊑ value := by
  simp only [unmapResult, mapResult, Aeneas.Std.bind_assoc]
  conv_rhs => rw [← Aeneas.Std.bind_pure value]
  apply bind_le
  intro s
  cases h : decode s with
  | none => simpa only [restore, h, Aeneas.Std.bind_div] using div_le (.ok s)
  | some r => simp only [restore, h, Aeneas.Std.bind_ok, sound s r h]; exact rel_refl

theorem representation_adjoint {R S : Type} (encode : R → S) (decode : S → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r)
    (sound : ∀ s r, decode s = some r → encode r = s)
    (source : Result R) (target : Result S) :
    mapResult encode source ⊑ target ↔ source ⊑ unmapResult decode target := by
  constructor
  · intro h
    have bound := unmap_mono decode _ _ h
    simpa only [unmap_map encode decode roundtrip] using bound
  · intro h
    exact rel_trans (map_mono encode _ _ h) (map_unmap_le encode decode sound target)

private theorem admissible_mapped_bound {R S : Type} (encode : R → S) (decode : S → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r)
    (sound : ∀ s r, decode s = some r → encode r = s) (bound : Result S) :
    admissible (fun source : Result R => mapResult encode source ⊑ bound) := by
  intro c hc h
  apply (representation_adjoint encode decode roundtrip sound _ _).mpr
  apply csup_le hc
  intro value member
  exact (representation_adjoint encode decode roundtrip sound _ _).mp (h value member)

private theorem admissible_bound {A B R : Type} (index : A → B) (bound : A → Result R) :
    admissible (fun f : B → Result R => ∀ x, f (index x) ⊑ bound x) := by
  apply admissible_pi
  intro x
  apply admissible_apply (fun _ value => value ⊑ bound x) (index x)
  intro c hc h
  exact csup_le hc h

def mapControl {A B R S : Type} (state : A → B) (result : R → S) :
    ControlFlow A R → ControlFlow B S
  | .cont next => .cont (state next)
  | .done value => .done (result value)

/-- Full loop-state/result representation bridge, including divergence and
monadic effects, conditional on an actual commuting step and checked codecs. -/
theorem state_result_encoding {A B R S : Type} (state : A → B)
    (encode : R → S) (decode : S → Option R)
    (roundtrip : ∀ r, decode (encode r) = some r)
    (sound : ∀ s r, decode s = some r → encode r = s)
    (source : A → Result (ControlFlow A R))
    (target : B → Result (ControlFlow B S))
    (step : ∀ x, target (state x) = Aeneas.Std.bind (source x)
      (fun outcome => .ok (mapControl state encode outcome))) (initial : A) :
    loop target (state initial) = mapResult encode (loop source initial) := by
  apply rel_antisymm
  · have all : ∀ x, loop target (state x) ⊑ mapResult encode (loop source x) := by
      apply loop.fixpoint_induct target
        (fun f => ∀ x, f (state x) ⊑ mapResult encode (loop source x))
        (admissible_bound state (fun x => mapResult encode (loop source x)))
      intro approx ih x
      dsimp only
      conv_rhs => unfold mapResult; rw [loop.eq_def]
      rw [step x]
      simp only [Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      apply bind_le
      intro outcome
      cases outcome with
      | cont next => exact ih next
      | done result =>
        simp only [mapControl, Aeneas.Std.bind_ok]
        exact rel_refl
    exact all initial
  · have all : ∀ x, mapResult encode (loop source x) ⊑ loop target (state x) := by
      apply loop.fixpoint_induct source
        (fun f => ∀ x, mapResult encode (f x) ⊑ loop target (state x))
      · exact admissible_pi_apply
          (fun (x : A) (value : Result R) => mapResult encode value ⊑ loop target (state x))
          (fun x => admissible_mapped_bound encode decode roundtrip sound (loop target (state x)))
      intro approx ih x
      dsimp only
      conv_rhs => rw [loop.eq_def, step x]
      simp only [mapResult, Aeneas.Std.bind_assoc, Aeneas.Std.bind_ok]
      apply bind_le
      intro outcome
      cases outcome with
      | cont next => exact ih next
      | done result =>
        simp only [mapControl, Aeneas.Std.bind_ok]
        exact rel_refl
    exact all initial

#print axioms unmap_map
#print axioms map_unmap_le
#print axioms representation_adjoint
#print axioms state_result_encoding
end AeneasLoopResult
