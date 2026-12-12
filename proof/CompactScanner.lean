import JsCarriedLoop
import ScannerSpec

/-! Structured scanner programs. Locals 0 through 4 hold length, checked
index, byte, incremented offset and incremented count respectively. -/
namespace CompactScanner
open JsLoops JsCarriedLoop

inductive Route where
  | llbc | aeneas
  deriving DecidableEq, Repr

def predicate : Route → Char → Option Char
  | .llbc, c => some c
  | .aeneas, _ => none

def advance (p : Nat) : Body :=
  .write .x (.lit p) (.write .i (.tmp 3) .cont)

def increment : Body :=
  .bind 4 (.checkedAdd .y 1)
    (.write .x (.lit 2) (.write .y (.tmp 4) (.write .i (.tmp 3) .cont)))

def classify (route : Route) : Body :=
  .branch none false (.eq (.tmp 2) (.lit 10)) (advance 0) <|
  .branch none false (.eq (.tmp 2) (.lit 35))
    (.branch (predicate route 'w') false (.eq (.slot .x) (.lit 0)) (advance 1) (advance 2)) <|
  .branch none true (.eq (.tmp 2) (.lit 32)) (advance 2) <|
  .branch (predicate route 'x') true (.eq (.slot .x) (.lit 1)) (advance 2) increment

def body (route : Route) : Body :=
  .bind 0 .length <|
  .branch (predicate route 's') true (.lt (.slot .i) (.tmp 0)) (.ret .x .y) <|
  .bind 1 (.indexGuard .i) <|
  .bind 2 (.load (.tmp 1)) <|
  .bind 3 (.checkedAdd .i 1) (classify route)

/-- The Aeneas caller supplies offset zero as argument four and projects
both private pair slots before constructing a fresh pair. LLBC initializes
the offset in the kernel and sends the result straight to the converter. -/
inductive Projection where
  | first | second

def Projection.read (pair : Nat × Nat) : Projection → Nat
  | .first => pair.1
  | .second => pair.2

inductive Adapter where
  | direct (initial : Nat)
  | repack (initial : Nat) (a b : Projection)

def adapter : Route → Adapter
  | .llbc => .direct 0
  | .aeneas => .repack 0 .first .second

def invoke (loop : Nat → Except Fault (Nat × Nat)) : Adapter → Except Fault (Nat × Nat)
  | .direct i => loop i
  | .repack i a b => do
      let result ← loop i
      return (a.read result, b.read result)

def entry (route : Route) (fuel : Nat) (v p h : Value) : Except Fault Value := do
  let .bytes bs := v | .error .thrown
  if bs.length > u32Max then .error .thrown else
    let .num x := p | .error .thrown
    if x > u32Max then .error .thrown else
      let .num y := h | .error .thrown
      if y > u32Max then .error .thrown else do
        let (a, b) ← invoke (fun i => run (body route) bs fuel ⟨x, y, i⟩) (adapter route)
        return .record [(ScannerJs.phase, .num a), (ScannerJs.headings, .num b)]

end CompactScanner
