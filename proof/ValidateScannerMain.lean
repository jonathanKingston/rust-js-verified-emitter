import ScannerValidation
import ScannerSpec

/- This IO driver is not trusted: the generated `parses` proof is rechecked by
Lean's kernel. No native_decide, new axiom, or externally supplied proof is used. -/
def main (args : List String) : IO UInt32 := do
  let [input, output] := args
    | throw (IO.userError "usage: ValidateScannerMain.lean SCANNER.mjs CERTIFICATE.lean")
  let text ← IO.FS.readFile input
  unless ScannerJs.validates text do
    IO.eprintln "Scanner translation validation rejected the JavaScript module."
    return 1
  let certificate := "import ScannerValidation\nimport ScannerSpec\n\n" ++
    "set_option maxRecDepth 32768\nset_option maxHeartbeats 4000000\n\n" ++
    "namespace ScannerArtifact\nopen Aeneas Aeneas.Std JsLoops ScannerJs ScannerValidation ScannerSpec\n\n" ++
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
    "/-- Feeding each returned state into the next call, any chunking of a stream\n" ++
    "    gives the result of scanning the concatenated bytes. -/\n" ++
    "theorem stream_implements_spec (chunks : List (List Nat)) (phase headings : Nat)\n" ++
    "    (small : ∀ c ∈ chunks, c.length ≤ u32Max) (validPhase : phase ≤ u32Max)\n" ++
    "    (validHeadings : headings ≤ u32Max) :\n" ++
    "    runChunks javascript chunks phase headings =\n" ++
    "      resultValue (scanBytes chunks.flatten phase headings) :=\n" ++
    "  runChunks_spec javascript parses chunks phase headings small validPhase validHeadings\n\n" ++
    "/-- From the initial state, the shipped module counts exactly the line-start\n" ++
    "    `# ` markers of the whole stream, however it is chunked. -/\n" ++
    "theorem stream_counts_markers (chunks : List (List Nat))\n" ++
    "    (small : ∀ c ∈ chunks, c.length ≤ u32Max) :\n" ++
    "    runChunks javascript chunks 0 0 =\n" ++
    "      if markers true chunks.flatten ≤ u32Max then\n" ++
    "        .ok (.record [(ScannerJs.phase, .num (endPhase 0 chunks.flatten)),\n" ++
    "          (ScannerJs.headings, .num (markers true chunks.flatten))])\n" ++
    "      else .error .thrown :=\n" ++
    "  runChunks_count javascript parses chunks small\n\n" ++
    "end ScannerArtifact\n\n" ++
    "#print axioms ScannerArtifact.parses\n" ++
    "#print axioms ScannerArtifact.scan_implements_spec\n" ++
    "#print axioms ScannerArtifact.scan_implements_model\n" ++
    "#print axioms ScannerArtifact.scan_bounded\n" ++
    "#print axioms ScannerArtifact.stream_implements_spec\n" ++
    "#print axioms ScannerArtifact.stream_counts_markers\n"
  IO.FS.writeFile output certificate
  IO.println "Scanner JavaScript parsed; generated certificate requires kernel checking."
  return 0
