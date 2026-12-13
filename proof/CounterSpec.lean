import AeneasJsCoreScalar
import AeneasScalarArtifact
import Bounded

/-!
# What every counter build must compute

The Rust counter is exported from its Aeneas model as a scalar tree
(`AeneasScalarArtifact`). This file proves, once, that the tree computes
`CounterModel.update_count`. Each counter build (the LLBC emitter's
`counter.mjs`, the Core backend's `counter-core.mjs` and the Aeneas unit
`counter-aeneas.mjs`) then only needs a kernel check that the symbolic
executor computes this tree from its exact bytes; the theorems below turn that
check into statements about the model.
-/
set_option Aeneas.customDoElab false

namespace CounterSpec
open Aeneas Aeneas.Std JsCore JsCore.Scalar JsCore.Sym AeneasJsCoreScalar

/-- The tree Aeneas exported for `CounterModel.update_count`. -/
def tree : Tree := (toTree AeneasScalarArtifact.program).getD Tree.panic

theorem translates : toTree AeneasScalarArtifact.program = some tree :=
  eq_some_getD (by decide +kernel)

theorem tree_spec0 (count : U32) (increment : Bool) :
    CounterModel.update_count count increment ⦃ n =>
      evalT ⟨[.num count.val, .bool increment], [], 0⟩ [] tree = .ok (.num n.val) ⦄ := by
  have ht : tree = .branch (.atom (.param 1)) (.branch (.less (.param 0) (.lit 10)) (.arith .add (.param 0) (.lit 1)) (.ret (.param 0))) (.branch (.greater (.param 0) (.lit 0)) (.arith .sub (.param 0) (.lit 1)) (.ret (.param 0))) := by
    simp [tree, toTree, toExpr, toCond, AeneasScalarArtifact.program]
  rw [ht]
  have hc : count.val ≤ 4294967295 := by scalar_tac
  have one : (1#u32 : U32).val = 1 := rfl
  unfold CounterModel.update_count
  cases increment
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h
      have h' : 0 < count.val := by simpa [UScalar.lt_equiv] using h
      apply WP.spec_mono (UScalar.sub_spec (x := count) (y := 1#u32) (by rw [one]; omega))
      intro n hn
      have hn' : (n.val : Int) = count.val - 1 := by rw [hn.1, one]; omega
      simp only [evalT, evalE, Cond.expr, compareNum, checked, Op.apply, List.getElem?_cons_succ,
        List.getElem?_cons_zero]
      simp [hn', u32Max, hc, h']
      omega
    · rename_i h
      have h' : count.val = 0 := by simp [UScalar.lt_equiv] at h; omega
      rw [WP.spec_ok]
      simp [evalT, evalE, Cond.expr, compareNum, h', u32Max]
  · simp only [↓reduceIte]
    split
    · rename_i h
      have h' : count.val < 10 := by simpa [UScalar.lt_equiv] using h
      apply WP.spec_mono (UScalar.add_spec (x := count) (y := 1#u32) (by rw [one]; scalar_tac))
      intro n hn
      have hn' : (n.val : Int) = count.val + 1 := by rw [hn, one]; omega
      have hlt : (count.val : Int) < 10 := by omega
      simp [evalT, evalE, Cond.expr, compareNum, checked, Op.apply, u32Max, hlt, hn', hc]
      have hb : 0 ≤ (count.val : Int) + 1 ∧ (count.val : Int) + 1 ≤ 4294967295 := by omega
      simp only [hb, and_self, ↓reduceIte]
    · rename_i h
      have h' : 10 ≤ count.val := by simp [UScalar.lt_equiv] at h; omega
      have hge : ¬ ((count.val : Int) < 10) := by omega
      rw [WP.spec_ok]
      simp [evalT, evalE, Cond.expr, compareNum, u32Max, hge]

theorem tree_spec (count : U32) (increment : Bool) :
    CounterModel.update_count count increment ⦃ n =>
      ∃ fuel, evalT ⟨[.num count.val, .bool increment], [], fuel⟩ [] tree = .ok (.num n.val) ⦄ :=
  WP.spec_mono (tree_spec0 count increment) (fun _ hn => ⟨0, hn⟩)

theorem typed (count : U32) (increment : Bool) :
    allOk (allocateAll [] [.num count.val, .bool increment]).2
      (pad 2 (allocateAll [] [.num count.val, .bool increment]).1) [.u32, .bool] = true := by
  have hc : count.val ≤ 4294967295 := by scalar_tac
  simp [allocateAll, allocate, pad, allOk, okTy, u32Max]
  omega

/-- The JavaScript function a build exports as `fname` computes the counter tree. -/
abbrev Computes (prog : Program) (path fname : String) : Prop :=
  (symExport 1000 prog path fname [.u32, .bool]).map Tree.canon = some tree.canon

theorem update_implements {prog : Program} {path : String} (hc : Computes prog path "update")
    (count : U32) (increment : Bool) :
    Implements (CounterModel.update_count count increment)
      (fun fuel => callExport fuel prog path "update" [.num count.val, .bool increment]) :=
  implements_of_spec hc _ (typed count increment) (by simpa [allocateAll, allocate] using tree_spec count increment)

theorem update_mut_implements {prog : Program} {path : String} (hc : Computes prog path "update_mut")
    (count : U32) (increment : Bool) :
    Implements (CounterModel.update_mut count increment)
      (fun fuel => callExport fuel prog path "update_mut" [.num count.val, .bool increment]) := by
  have : CounterModel.update_mut count increment = CounterModel.update_count count increment := by
    simp [CounterModel.update_mut, CounterModel.Counter.update]
  rw [this]
  exact implements_of_spec hc _ (typed count increment) (by simpa [allocateAll, allocate] using tree_spec count increment)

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
