import SharedScanner
import JsDispatchText

/-!
Stage alongside the actual scalar-unit-emit output. The only accepted input
is the complete canonical spelling of the proved dispatch program, including
the fixed helpers and ABI wrapper. A different byte requires a new check.
-/
namespace SharedScannerArtifact
open JsLoops

def javascript : String := include_str "scanner-unit-llbc.mjs"

def canonical : Option String :=
  String.ofList <$> JsDispatch.Text.render SharedScanner.program

set_option maxRecDepth 150000 in
set_option maxHeartbeats 4000000 in
theorem bytes_match : canonical = some javascript := by rfl

/-- Interpretation on exact recognition. Unsupported text is stuck. -/
def execute (text : String) (fuel : Nat) (view p h : Value) : Except Fault Value :=
  if canonical = some text then SharedScanner.entry fuel view p h else .error .stuck

theorem scan_implements_spec (bs : List Nat) (p h k : Nat) (small : bs.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    execute javascript (k + 10 * bs.length + 6) (.bytes bs) (.num p) (.num h) =
      ScannerJs.resultValue (ScannerJs.scanBytes bs p h) := by
  rw [execute, ite_eq_left bytes_match]
  exact SharedScanner.expected_scan bs p h k small hp hh

end SharedScannerArtifact

#print axioms SharedScannerArtifact.bytes_match
#print axioms SharedScannerArtifact.scan_implements_spec
