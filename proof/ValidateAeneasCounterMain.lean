import AeneasCounterValidation

/- This IO driver is not trusted: the generated `parses` proof is rechecked by
Lean's kernel. No native_decide, new axiom, or externally supplied proof is used. -/
def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | throw (IO.userError "usage: ValidateAeneasCounterMain.lean COUNTER.mjs CERTIFICATE.lean")
  let text ← IO.FS.readFile input
  unless AeneasCounterValidation.validates text do
    IO.eprintln "Counter translation validation rejected the JavaScript module."
    return 1
  let certificate := "import AeneasCounterValidation\n\n" ++
    "set_option Aeneas.customDoElab false\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 16000000\n\n" ++
    "namespace AeneasCounterArtifact\nopen Aeneas Aeneas.Std AeneasCounterValidation\n\n" ++
    "-- Exact module bytes read by the validator; parsing is checked by reduction.\n" ++
    "def javascript : String := " ++ reprStr text ++ "\n\n" ++
    "def characters : List Char := " ++ reprStr text.toList ++ "\n\n" ++
    "theorem characters_match : String.ofList characters = javascript := by rfl\n\n" ++
    "-- Independently read the browser artifact during elaboration.\n" ++
    "theorem bytes_match : javascript = include_str \"../../dist/counter-aeneas.mjs\" := by rfl\n\n" ++
    "theorem parses : parseModule javascript = some expected := by\n" ++
    "  rw [← characters_match]\n" ++
    "  simp only [parseModule, ScalarCounterSyntax.parseModule, String.toList_ofList]\n" ++
    "  rfl\n\n" ++
    "theorem update_implements_model (count : U32) (increment : Bool) :\n" ++
    "    execute javascript false count increment =\n" ++
    "      (do pure (.num (← CounterModel.update_count count increment))) :=\n" ++
    "  certified_update javascript parses count increment\n\n" ++
    "theorem update_mut_implements_model (count : U32) (increment : Bool) :\n" ++
    "    execute javascript true count increment =\n" ++
    "      (do pure (.num (← CounterModel.update_mut count increment))) :=\n" ++
    "  certified_update_mut javascript parses count increment\n\n" ++
    "theorem update_mut_bounded (count : U32) (increment : Bool) (valid : count.val ≤ 10) :\n" ++
    "    execute javascript true count increment ⦃ value => ∃ n : U32,\n" ++
    "      value = CounterValidation.Value.num n ∧ n.val ≤ 10 ⦄ :=\n" ++
    "  certified_bounded javascript parses count increment valid\n\n" ++
    "end AeneasCounterArtifact\n\n" ++
    "#print axioms AeneasCounterArtifact.update_implements_model\n" ++
    "#print axioms AeneasCounterArtifact.update_mut_implements_model\n" ++
    "#print axioms AeneasCounterArtifact.update_mut_bounded\n"
  IO.FS.writeFile output certificate
  IO.println "Counter JavaScript parsed; generated certificate requires kernel checking."
  return 0
