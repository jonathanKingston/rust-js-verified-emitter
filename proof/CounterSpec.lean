import AeneasJsCoreSound
import AeneasScalarArtifact
import Bounded

/-!
# What every counter build must compute

The Rust counter is exported from its Aeneas model as a scalar tree
(`AeneasScalarArtifact`, whose `source_eq` proves that the tree computes
`CounterModel.update_count`). Nothing here is a proof about that tree or about
any JavaScript: `AeneasJsCoreSound.export_spec_u32`, proved once for every
scalar tree, turns a build's kernel-checked `Computes` fact (the symbolic
executor computes the Lean reading of the tree from the export's exact bytes)
into statements about the model. The one counter-specific fact is that the Rust
function never panics (`update_count_total`).
-/
set_option Aeneas.customDoElab false

namespace CounterSpec
open Aeneas Aeneas.Std JsCore JsCore.Scalar JsCore.Sym AeneasJsCoreScalar

/-- The tree Aeneas exported for `CounterModel.update_count`. -/
def tree : Tree := (toTree AeneasScalarArtifact.program).getD Tree.panic

theorem translates : toTree AeneasScalarArtifact.program = some tree :=
  eq_some_getD (by decide +kernel)

/-- The Rust function never panics. This is a fact about the Rust program
(both arithmetic steps are guarded), not about any JavaScript. -/
theorem update_count_total (count : U32) (increment : Bool) :
    CounterModel.update_count count increment ⦃ _ => True ⦄ := by
  unfold CounterModel.update_count
  split
  · split
    · step with U32.add_spec
    · simp
  · split
    · step with U32.sub_spec
    · simp

theorem update_mut_eq (count : U32) (increment : Bool) :
    CounterModel.update_mut count increment = CounterModel.update_count count increment := by
  simp [CounterModel.update_mut, CounterModel.Counter.update]

theorem good (count : U32) (increment : Bool) :
    ∀ v ∈ [AeneasScalar.Value.uint count, .boolean increment], AeneasJsCoreSound.Good v := by
  simp [AeneasJsCoreSound.Good]

/-- The JavaScript function a build exports as `fname` computes the counter tree. -/
abbrev Computes (prog : Program) (path fname : String) : Prop :=
  (symExport 1000 prog path fname [.u32, .bool]).map Tree.canon = some tree.canon

theorem update_implements {prog : Program} {path : String} (hc : Computes prog path "update")
    (count : U32) (increment : Bool) :
    Implements (CounterModel.update_count count increment)
      (fun fuel => callExport fuel prog path "update" [.num count.val, .bool increment]) :=
  WP.spec_mono (AeneasJsCoreSound.export_spec_u32 hc translates _ (good count increment) rfl
    (AeneasScalarArtifact.source_eq count increment) (update_count_total count increment))
    (fun _ h => h.2)

theorem update_mut_implements {prog : Program} {path : String} (hc : Computes prog path "update_mut")
    (count : U32) (increment : Bool) :
    Implements (CounterModel.update_mut count increment)
      (fun fuel => callExport fuel prog path "update_mut" [.num count.val, .bool increment]) := by
  rw [update_mut_eq]
  exact WP.spec_mono (AeneasJsCoreSound.export_spec_u32 hc translates _ (good count increment) rfl
    (AeneasScalarArtifact.source_eq count increment) (update_count_total count increment))
    (fun _ h => h.2)

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem rejects {prog : Program} {path fname : String} (hc : Computes prog path fname) (inputs : List Input)
    (bad : allOk (allocateAll [] inputs).2 (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    ∃ fuel, callExport fuel prog path fname inputs = .error .thrown :=
  rejects_of hc inputs bad

/-- The bound proved of the model, for the JavaScript build. -/
theorem update_mut_bounded {prog : Program} {path : String} (hc : Computes prog path "update_mut")
    (count : U32) (increment : Bool) (valid : count.val ≤ 10) :
    ∃ n : U32, n.val ≤ 10 ∧ ∃ fuel h,
      callExport fuel prog path "update_mut" [.num count.val, .bool increment] = .ok (.num n.val, h) := by
  have spec := WP.spec_and (update_mut_implements hc count increment)
    (_root_.update_mut_bounded count increment valid)
  obtain ⟨n, hcall, hn⟩ := WP.spec_exists spec
  exact ⟨n, hn, hcall⟩

end CounterSpec
