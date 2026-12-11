import ScannerValidation

/- This IO driver is not trusted: the generated `parses` proof is rechecked by
Lean's kernel. No native_decide, new axiom, or externally supplied proof is used. -/
def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | throw (IO.userError "usage: ValidateScannerMain.lean SCANNER.mjs CERTIFICATE.lean")
  let text ← IO.FS.readFile input
  unless ScannerJs.validates text do
    IO.eprintln "Scanner translation validation rejected the JavaScript module."
    return 1
  let certificate := "import ScannerValidation\n\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\n" ++
    "namespace ScannerArtifact\nopen Aeneas Aeneas.Std JsLoops ScannerJs ScannerValidation\n\n" ++
    "-- Exact module bytes read by the validator; parsing is checked by reduction.\n" ++
    "def javascript : String := " ++ reprStr text ++ "\n\n" ++
    "def characters : List Char := " ++ reprStr text.toList ++ "\n\n" ++
    "theorem characters_match : String.ofList characters = javascript := by decide +kernel\n\n" ++
    "-- Independently read the browser artifact during elaboration.\n" ++
    "theorem bytes_match : javascript = include_str \"../../dist/scanner.mjs\" := by rfl\n\n" ++
    "theorem parses : parseModule javascript = some expected := by\n" ++
    "  rw [← characters_match]\n" ++
    "  simp only [parseModule, String.toList_ofList]\n" ++
    "  rfl\n\n" ++
    "/-- For every byte chunk and valid `u32` state, the shipped module computes the\n" ++
    "    heading-marker state machine, or throws on heading-count overflow. -/\n" ++
    "theorem scan_implements_spec (bytes : List Nat) (phase headings fuel : Nat)\n" ++
    "    (small : bytes.length ≤ u32Max) (validPhase : phase ≤ u32Max)\n" ++
    "    (validHeadings : headings ≤ u32Max) :\n" ++
    "    execute javascript (fuel + 10 * bytes.length + 20)\n" ++
    "      [.bytes bytes, .num phase, .num headings] =\n" ++
    "      resultValue (scanBytes bytes phase headings) :=\n" ++
    "  certified_spec javascript parses bytes phase headings fuel small validPhase validHeadings\n\n" ++
    "/-- The shipped module implements the Aeneas model of `src/scanner.rs`. -/\n" ++
    "theorem scan_implements_model (chunk : Slice U8) (phase headings : U32) (fuel : Nat)\n" ++
    "    (small : chunk.length ≤ U32.max) :\n" ++
    "    execute javascript (fuel + 10 * chunk.length + 20)\n" ++
    "      [.bytes (bytesOf chunk), .num phase.val, .num headings.val] =\n" ++
    "      toJs (MarkdownModel.scan chunk phase headings) :=\n" ++
    "  certified_model javascript parses chunk phase headings fuel small\n\n" ++
    "/-- With a valid phase and room for one heading per byte, the shipped module\n" ++
    "    returns normally with a phase in `0..=2`. -/\n" ++
    "theorem scan_bounded (chunk : Slice U8) (phase headings : U32) (fuel : Nat)\n" ++
    "    (small : chunk.length ≤ U32.max) (valid : phase.val ≤ 2)\n" ++
    "    (room : headings.val + chunk.length ≤ U32.max) :\n" ++
    "    ∃ p h : Nat, p ≤ 2 ∧ execute javascript (fuel + 10 * chunk.length + 20)\n" ++
    "      [.bytes (bytesOf chunk), .num phase.val, .num headings.val] =\n" ++
    "      .ok (.record [(ScannerJs.phase, .num p), (ScannerJs.headings, .num h)]) :=\n" ++
    "  certified_bounded javascript parses chunk phase headings fuel small valid room\n\n" ++
    "end ScannerArtifact\n\n" ++
    "#print axioms ScannerArtifact.parses\n" ++
    "#print axioms ScannerArtifact.scan_implements_spec\n" ++
    "#print axioms ScannerArtifact.scan_implements_model\n" ++
    "#print axioms ScannerArtifact.scan_bounded\n"
  IO.FS.writeFile output certificate
  IO.println "Scanner JavaScript parsed; generated certificate requires kernel checking."
  return 0
