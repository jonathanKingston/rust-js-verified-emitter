import Aeneas

/-!
# Partial correctness of Aeneas loops

`Aeneas.Std.loop` is a `partial_fixpoint`, so a loop may diverge and the usual
Aeneas specs (`⦃ ⦄`, total correctness) need a decreasing measure. A
translation validator does not know one. `PC R Q m` says instead: if `m`
returns `v` then `Q v`, and if it fails with `e` then `R e`; divergence is
allowed. `loop_pc` proves it for any loop from an invariant alone, by fixpoint
induction (`loop.fixpoint_induct`) on the partial-correctness predicate of
`Aeneas.Data.Coinductive.DWLP`, which is admissible.

The post-conditions may depend on the loop's starting state (`Q x`, `R x`): a
proof that relates each Aeneas loop state to a JavaScript loop state uses that
to say what the JavaScript loop does from the matching state.
-/

namespace AeneasLoop
open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Data.Coinductive Lean.Order

unseal Result

/-- Effect semantics where a failure `e` is allowed when `R e`. -/
def theta (R : Error → Prop) : EffectWP RustEffect where
  State := Unit
  wp effect _ _ := match effect with
    | .fail e => R e

instance (R : Error → Prop) : EffectWP.Monotonic (theta R) where
  wp_monotonic {effect} _ _ _ _ h := by cases effect; exact h

instance (R : Error → Prop) : EffectWP.Conjunctive (theta R) where
  wp_conj {effect} _ _ hNonempty hAll := by
    obtain ⟨C₀, hC₀⟩ := hNonempty
    cases effect; exact hAll C₀ hC₀

/-- Partial correctness: `ok v` gives `Q v`, `fail e` gives `R e`, divergence gives nothing. -/
def PC {β : Type u} (R : Error → Prop) (Q : β → Prop) (m : Result β) : Prop :=
  DWLP (theta R) m (fun v _ => Q v) ()

variable {β : Type u} {γ : Type v}

theorem pc_ok {R : Error → Prop} {Q : β → Prop} {m : Result β} {v : β}
    (h : PC R Q m) (hm : m = ok v) : Q v := by
  subst hm; exact DWLP.ret_iff.mp h

theorem pc_fail {R : Error → Prop} {Q : β → Prop} {m : Result β} {e : Error}
    (h : PC R Q m) (hm : m = fail e) : R e := by
  subst hm; exact DWLP.vis_view (θ := theta R) h

theorem pc_of {R : Error → Prop} {Q : β → Prop} (m : Result β)
    (hok : ∀ v, m = ok v → Q v) (hfail : ∀ e, m = fail e → R e) : PC R Q m := by
  cases m using ITree.cases with
  | ret v => exact DWLP.ret_iff.mpr (hok v rfl)
  | div => exact DWLP.div
  | vis effect k =>
    cases effect with
    | fail e =>
      have hk : k = PEmpty.elim := funext fun x => nomatch x
      subst hk
      exact DWLP.vis (hfail e rfl)

theorem pc_mono {R R' : Error → Prop} {Q Q' : β → Prop} {m : Result β} (h : PC R Q m)
    (hR : ∀ e, R e → R' e) (hQ : ∀ v, Q v → Q' v) : PC R' Q' m :=
  pc_of m (fun v hv => hQ v (pc_ok h hv)) (fun e he => hR e (pc_fail h he))

theorem pc_bind {R : Error → Prop} {Q₁ : β → Prop} {Q : γ → Prop}
    {m : Result β} {k : β → Result γ}
    (h : PC R Q₁ m) (hk : ∀ v, Q₁ v → PC R Q (k v)) : PC R Q (Std.bind m k) :=
  DWLP.bind h fun v _ hv => hk v hv

theorem pc_admissible (R : Error → Prop) (Q : β → Prop) :
    admissible (fun m : Result β => PC R Q m) :=
  DWLP.admissible (theta R) _ ()

/-- Partial correctness of a loop from an invariant, with no measure. Going
round again from `x` to `x'` must carry the post-conditions of `x'` back to `x`. -/
theorem loop_pc {α : Type w} (Inv : α → Prop) (R : α → Error → Prop) (Q : α → β → Prop)
    (body : α → Result (ControlFlow α β))
    (hstep : ∀ x, Inv x → PC (R x) (fun r => match r with
      | .cont x' => Inv x' ∧ (∀ e, R x' e → R x e) ∧ (∀ y, Q x' y → Q x y)
      | .done y => Q x y) (body x)) :
    ∀ x, Inv x → PC (R x) (Q x) (loop body x) := by
  refine loop.fixpoint_induct body (fun f => ∀ x, Inv x → PC (R x) (Q x) (f x)) ?_ ?_
  · exact admissible_pi _ fun x => admissible_pi _ fun _ =>
      admissible_apply (fun x m => PC (R x) (Q x) m) x (pc_admissible (R x) (Q x))
  · intro f ih x hx
    refine pc_bind (hstep x hx) fun r hr => ?_
    cases r with
    | cont x' => exact pc_mono (ih x' hr.1) hr.2.1 hr.2.2
    | done y => exact DWLP.ret_iff.mpr hr

end AeneasLoop
