import JsCoreParse

/- This IO driver is not trusted. It only fails fast when the module does not
parse, and writes a certificate whose every claim is rechecked by Lean's
kernel: that the exact bytes parse under `JsCore.Parse`, that the general
checker `JsCore.Scalar.checkExport` accepts both exports against the tree
Aeneas exported for the model, and the model theorems that follow from the
checker's soundness theorem. No native_decide, new axiom, or externally
supplied proof is used. -/

def certificateBody : String := r#"def modules : List (String × List Char) := [("counter-aeneas.mjs", characters)]

/-- The module the shared JsCore parser reads from those bytes. -/
def program : Program := (parseProgramChars modules).getD []

theorem parses : parseProgramChars modules = some program :=
  eq_some_getD (by decide +kernel)

/-- The tree Aeneas exported for `CounterModel.update_count`. -/
def tree : JsCore.Scalar.Tree := (toTree AeneasScalarArtifact.program).getD JsCore.Scalar.Tree.panic

theorem translates : toTree AeneasScalarArtifact.program = some tree :=
  eq_some_getD (by decide +kernel)

theorem update_accepted :
    checkExport 256 program "counter-aeneas.mjs" "update" [.u32, .bool] tree = true := by
  decide +kernel

theorem update_mut_accepted :
    checkExport 256 program "counter-aeneas.mjs" "update_mut" [.u32, .bool] tree = true := by
  decide +kernel

theorem tree_spec (count : U32) (increment : Bool) :
    CounterModel.update_count count increment ⦃ n =>
      evalT [.num count.val, .bool increment] [] tree = .ok (.num n.val) ⦄ := by
  have ht : tree = .branch (.atom (.param 1)) (.branch (.less (.param 0) (.lit 10)) (.arith .add (.param 0) (.lit 1)) (.ret (.param 0))) (.branch (.greater (.param 0) (.lit 0)) (.arith .sub (.param 0) (.lit 1)) (.ret (.param 0))) := by
    simp [tree, toTree, toExpr, toCond, AeneasScalarArtifact.program]
  rw [ht]
  have hc : count.val ≤ 4294967295 := by scalar_tac
  have one : (1#u32 : U32).val = 1 := rfl
  have zero : (0#u32 : U32).val = 0 := rfl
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

theorem typed (count : U32) (increment : Bool) :
    allOk (pad 2 (allocateAll [] [.num count.val, .bool increment]).1) [.u32, .bool] = true := by
  have hc : count.val ≤ 4294967295 := by scalar_tac
  simp [allocateAll, allocate, pad, allOk, okTy, u32Max]
  omega

theorem update_implements_model (count : U32) (increment : Bool) (fuel : Nat) (enough : 6200 ≤ fuel) :
    Implements (CounterModel.update_count count increment)
      (callExport fuel program "counter-aeneas.mjs" "update" [.num count.val, .bool increment]) :=
  implements_of_spec update_accepted _ (typed count increment) fuel (by unfold cost; simp; omega)
    (tree_spec count increment)

theorem update_mut_implements_model (count : U32) (increment : Bool) (fuel : Nat) (enough : 6200 ≤ fuel) :
    Implements (CounterModel.update_mut count increment)
      (callExport fuel program "counter-aeneas.mjs" "update_mut" [.num count.val, .bool increment]) := by
  have : CounterModel.update_mut count increment = CounterModel.update_count count increment := by
    simp [CounterModel.update_mut, CounterModel.Counter.update]
  rw [this]
  exact implements_of_spec update_mut_accepted _ (typed count increment) fuel (by unfold cost; simp; omega)
    (tree_spec count increment)

/-- Any other arguments (wrong types, out of range, missing) are refused with a thrown error. -/
theorem update_rejects (inputs : List Input) (fuel : Nat) (enough : 6200 ≤ fuel)
    (bad : allOk (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    callExport fuel program "counter-aeneas.mjs" "update" inputs = .error .thrown :=
  (checkExport_sound update_accepted inputs fuel (by unfold cost; simp; omega)).2 bad

theorem update_mut_rejects (inputs : List Input) (fuel : Nat) (enough : 6200 ≤ fuel)
    (bad : allOk (pad 2 (allocateAll [] inputs).1) [.u32, .bool] = false) :
    callExport fuel program "counter-aeneas.mjs" "update_mut" inputs = .error .thrown :=
  (checkExport_sound update_mut_accepted inputs fuel (by unfold cost; simp; omega)).2 bad

/-- The bound the old reference proof stated, now for the shipped bytes. -/
theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) (fuel : Nat)
    (enough : 6200 ≤ fuel) :
    ∃ n : U32, n.val ≤ 10 ∧ ∃ h,
      callExport fuel program "counter-aeneas.mjs" "update_mut" [.num count.val, .bool increment] =
        .ok (.num n.val, h) := by
  have spec := WP.spec_and (update_mut_implements_model count increment fuel enough)
    (_root_.update_mut_bounded count increment valid)
  obtain ⟨n, ⟨h, hcall⟩, hn⟩ := WP.spec_exists spec
  exact ⟨n, hn, h, hcall⟩

end AeneasCounterArtifact
#print axioms AeneasCounterArtifact.update_implements_model
#print axioms AeneasCounterArtifact.update_mut_implements_model
#print axioms AeneasCounterArtifact.update_rejects
#print axioms AeneasCounterArtifact.update_mut_rejects
#print axioms AeneasCounterArtifact.update_mut_bounded
"#

def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | throw (IO.userError "usage: ValidateAeneasCounterMain.lean COUNTER.mjs CERTIFICATE.lean")
  let text ← IO.FS.readFile input
  if (JsCore.Parse.parseProgram [("counter-aeneas.mjs", text)]).isNone then
    IO.eprintln "Counter translation validation rejected the JavaScript module: it does not parse as JsCore."
    return 1
  let certificate :=
    "import JsCoreParse\nimport AeneasJsCoreScalar\nimport AeneasScalarArtifact\nimport Bounded\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 100000\n\n" ++
    "namespace AeneasCounterArtifact\n" ++
    "open Aeneas Aeneas.Std JsCore JsCore.Parse JsCore.Scalar AeneasJsCoreScalar\n\n" ++
    "-- Exact module bytes read by the driver; everything below is kernel-checked.\n" ++
    "def javascript : String := " ++ reprStr text ++ "\n\n" ++
    "def characters : List Char := " ++ reprStr text.toList ++ "\n\n" ++
    "theorem characters_match : String.ofList characters = javascript := by rfl\n\n" ++
    "-- Independently read the browser artifact during elaboration.\n" ++
    "theorem bytes_match : javascript = include_str \"../../dist/counter-aeneas.mjs\" := by rfl\n\n" ++
    certificateBody
  IO.FS.writeFile output certificate
  IO.println "Counter JavaScript parsed; generated certificate requires kernel checking."
  return 0
