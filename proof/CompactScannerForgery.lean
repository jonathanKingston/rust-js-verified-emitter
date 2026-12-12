import CompactScannerBytes

/- Negative control only. Even a coherent change to both text and AST
cannot justify the original scanner semantics. -/
namespace CompactScannerForgery
open JsCarriedLoop CompactScanner

def alter : Body → Body
  | .branch saved neg test yes no =>
    let changed := match test with
      | .eq a (.lit 35) => Test.eq a (.lit 36)
      | t => t
    .branch saved neg changed (alter yes) (alter no)
  | .bind id op rest => .bind id op (alter rest)
  | .write dst src rest => .write dst src (alter rest)
  | t => t

def forged : Route → String
  | .llbc => include_str "altered-llbc.mjs"
  | .aeneas => include_str "altered-aeneas.mjs"

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
theorem coherent (r : Route) : Text.renderBody r (alter (body r)) = forged r := by
  cases r <;> rfl

def observation (program : Body) := run program [35, 32] 3 ⟨0, 0, 0⟩
def expected := result (ScannerJs.scanBytes [35, 32] 0 0)

theorem counterexample (r : Route) : observation (alter (body r)) ≠ expected := by
  have actual : observation (alter (body r)) = .ok (2, 0) := by cases r <;> rfl
  rw [actual, show expected = .ok (2, 1) from rfl]
  intro e
  cases e

end CompactScannerForgery

#print axioms CompactScannerForgery.coherent
#print axioms CompactScannerForgery.counterexample
