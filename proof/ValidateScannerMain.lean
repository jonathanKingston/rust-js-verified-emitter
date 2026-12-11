import ScannerJs

/- This IO driver is not trusted: the generated `parses` proof is rechecked by
Lean's kernel. No native_decide, new axiom, or externally supplied proof is used. -/
def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | throw (IO.userError "usage: ValidateScannerMain.lean SCANNER.mjs CERTIFICATE.lean")
  let text ← IO.FS.readFile input
  unless ScannerJs.validates text do
    IO.eprintln "Scanner translation validation rejected the JavaScript module."
    return 1
  let certificate := "import ScannerJs\n\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\n" ++
    "namespace ScannerArtifact\nopen JsLoops ScannerJs\n\n" ++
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
    "end ScannerArtifact\n\n" ++
    "#print axioms ScannerArtifact.parses\n" ++
    "#print axioms ScannerArtifact.scan_implements_spec\n"
  IO.FS.writeFile output certificate
  IO.println "Scanner JavaScript parsed; generated certificate requires kernel checking."
  return 0
