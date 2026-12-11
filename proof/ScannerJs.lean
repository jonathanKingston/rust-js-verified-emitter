import JsLoops

/-!
The emitted Markdown heading scanner as an abstract JavaScript program, and a
proof that it computes a byte-level state machine for every input.

`expected` is the reference AST that the shipped `dist/scanner.mjs` must parse
to. It is **not assumed correct**: `expected_scan` executes it symbolically for
every byte list and initial state. `ScannerValidation.lean` then connects the
state machine to the Aeneas model of the Rust source.
-/
namespace ScannerJs
open JsLoops

/-- The exact accepted import and input-guard definitions. Their behavior on
the modeled values is represented by the interpreter's `checkBytes`/`checkU32`
statements and the `add` primitive contract. -/
def preamble : String := "// Generated from Charon LLBC.\nimport { addU32 as $add } from \"./scalar-add.mjs\";\n\nfunction $bytes(value) {\n  if (!(value instanceof Uint8Array) || value.length > 0xffffffff) {\n    throw new TypeError(\"Expected a Rust byte slice\");\n  }\n}\n\nfunction $u32(value) {\n  if (!Number.isInteger(value) || value < 0 || value > 0xffffffff) {\n    throw new RangeError(\"Expected a Rust u32\");\n  }\n}\n\n"

def parseModule (text : String) : Option Module := parseChars preamble.toList text.toList

/-! ## Reference AST -/

def chunk : Name := ['c', 'h', 'u', 'n', 'k']
def phase : Name := ['p', 'h', 'a', 's', 'e']
def headings : Name := ['h', 'e', 'a', 'd', 'i', 'n', 'g', 's']
def offset : Name := ['o', 'f', 'f', 's', 'e', 't']
def byte : Name := ['b', 'y', 't', 'e']
def v0 : Name := ['v', '0']
def loopLabel : Name := ['$', 'l', 'o', 'o', 'p', '0']
def scanName : Name := ['$', 'r', 'u', 's', 't', '_', 's', 'c', 'a', 'n']
def scanExport : Name := ['s', 'c', 'a', 'n']

open Expr Stmt in
def newline : List Stmt := [.assign phase (.lit 0), .cont (some loopLabel)]

open Expr Stmt in
def hash : List Stmt :=
  [.branch (.strictEq (.var phase) (.lit 0)) [.assign phase (.lit 1), .cont (some loopLabel)] [],
    .brk]

open Expr Stmt in
def space : List Stmt :=
  [.branch (.strictEq (.var phase) (.lit 1))
      [.assign headings (.call .add [.var headings, .lit 1])] [], .brk]

def switchClauses : List (Option Nat × List Stmt) :=
  [(some 10, newline), (some 35, hash), (some 32, space), (none, [.brk])]

open Expr Stmt in
def loopBody : List Stmt := [
  .assign byte (.index chunk (.var offset)),
  .addAssign offset 1,
  .switch (.var byte) switchClauses,
  .assign phase (.lit 2)]

open Expr Stmt in
def scanLoop : Stmt := .loop (some loopLabel) (.lt (.var offset) (.length chunk)) loopBody

open Expr Stmt in
def returnStmt : Stmt := .ret (.record [(phase, phase), (headings, headings)])

open Expr Stmt in
def expected : Module := ⟨[
  ⟨scanName, [chunk, phase, headings], [
    .checkBytes chunk, .checkU32 phase, .checkU32 headings,
    .declare [v0, offset, byte],
    .assign offset (.lit 0),
    scanLoop,
    returnStmt]⟩],
  [(scanName, scanExport)]⟩

def validates (text : String) : Bool := parseModule text == some expected

/-! ## Byte-level specification -/

/-- One byte of the heading-marker state machine; `none` is the checked-add
panic when a heading would exceed `u32::MAX`. -/
def step (p h b : Nat) : Option (Nat × Nat) :=
  if b = 10 then some (0, h)
  else if b = 35 ∧ p = 0 then some (1, h)
  else if b = 32 ∧ p = 1 then
    if h + 1 ≤ u32Max then some (2, h + 1) else none
  else some (2, h)

def scanBytes : List Nat → Nat → Nat → Option (Nat × Nat)
  | [], p, h => some (p, h)
  | b :: bs, p, h => match step p h b with
    | some (p, h) => scanBytes bs p h
    | none => none

def resultValue : Option (Nat × Nat) → Except Fault Value
  | some (p, h) => .ok (.record [(phase, .num p), (headings, .num h)])
  | none => .error .thrown

/-! ## Symbolic execution -/

def frame (bs : List Nat) (p h o : Nat) (b : Value) : Locals :=
  [(chunk, .bytes bs), (phase, .num p), (headings, .num h), (v0, .undef),
    (offset, .num o), (byte, b)]

theorem step_bound {p h b p' h' : Nat} (hh : h ≤ u32Max) (s : step p h b = some (p', h')) :
    h' ≤ u32Max := by
  unfold step at s
  split at s
  · cases s; exact hh
  · split at s
    · cases s; exact hh
    · split at s
      · split at s
        · cases s; assumption
        · cases s
      · cases s; exact hh

/-! ## Loop iteration -/

theorem switch_other (x : Nat) (a : x ≠ 10) (b : x ≠ 35) (c : x ≠ 32) :
    switchFrom switchClauses x = [.brk] := by
  simp [switchFrom, switchClauses, List.findIdx?_cons, Ne.symm a, Ne.symm b, Ne.symm c]
theorem switch_10 : switchFrom switchClauses 10 = newline ++ hash ++ space ++ [.brk] := by rfl
theorem switch_35 : switchFrom switchClauses 35 = hash ++ space ++ [.brk] := by rfl
theorem switch_32 : switchFrom switchClauses 32 = space ++ [.brk] := by rfl

-- One shared simp set per case split; not every case uses every fact.
set_option linter.unusedSimpArgs false in
theorem body_step (bs : List Nat) (p h o g : Nat) (bv : Value)
    (inside : o < bs.length) (small : bs.length ≤ u32Max) (hh : h ≤ u32Max) :
    exec (g + 8) loopBody (frame bs p h o bv) =
      match step p h bs[o] with
      | some (p', h') =>
          if bs[o] = 10 ∨ (bs[o] = 35 ∧ p = 0) then
            .ok (.cont (some loopLabel), frame bs p' h' (o + 1) (.num bs[o]))
          else .ok (.next, frame bs p' h' (o + 1) (.num bs[o]))
      | none => .error .thrown := by
  have safe : o + 1 < safeLimit := by unfold safeLimit; unfold u32Max at small; omega
  unfold u32Max at hh
  by_cases b10 : bs[o] = 10
  · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_10, newline, hash, space,
      chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b10, List.getElem?_eq_getElem inside, matchesLabel]
  by_cases b35 : bs[o] = 35
  · by_cases p0 : p = 0
    · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_35, newline, hash, space,
        chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b35, p0, List.getElem?_eq_getElem inside]
    · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_35, newline, hash, space,
        chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b35, p0, List.getElem?_eq_getElem inside]
  by_cases b32 : bs[o] = 32
  · by_cases p1 : p = 1
    · by_cases room : h + 1 ≤ 4294967295
      · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_32, newline, hash, space,
          chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b32, p1, room, hh, primitive, u32Max, List.getElem?_eq_getElem inside]
      · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_32, newline, hash, space,
          chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b32, p1, room, hh, primitive, u32Max, List.getElem?_eq_getElem inside]
    · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_32, newline, hash, space,
        chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b32, p1, List.getElem?_eq_getElem inside]
  · simp (config := {decide := true}) [exec, stmtStep, andThen, loopBody, frame, evalExpr, lookup, store, switch_other _ b10 b35 b32,
      chunk, phase, headings, offset, byte, v0, loopLabel, safe, step, b10, b35, b32, List.getElem?_eq_getElem inside]

def loopOut (bs : List Nat) (bv : Value) : Option (Nat × Nat) → Except Fault (Flow × Locals)
  | some (p, h) => .ok (.next, frame bs p h bs.length bv)
  | none => .error .thrown

theorem exec_nil_pos {k : Nat} (pos : 0 < k) (ls : Locals) : exec k [] ls = .ok (.next, ls) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem loop_test (bs : List Nat) (p h o : Nat) (bv : Value) :
    evalExpr (frame bs p h o bv) (.lt (.var offset) (.length chunk)) =
      .ok (.bool (decide (o < bs.length))) := by
  simp [evalExpr, frame, lookup, offset, chunk, phase, headings, v0, byte]

set_option linter.unusedSimpArgs false in
theorem loop_spec (bs : List Nat) (small : bs.length ≤ u32Max) : ∀ (n o p h g : Nat) (bv : Value),
    o + n = bs.length → h ≤ u32Max →
    ∃ bv', exec (g + 10 * n + 10) [scanLoop] (frame bs p h o bv) =
      loopOut bs bv' (scanBytes (bs.drop o) p h) := by
  intro n
  induction n with
  | zero =>
    intro o p h g bv len hh
    refine ⟨bv, ?_⟩
    have : o = bs.length := by omega
    subst this
    simp [exec, stmtStep, andThen, scanLoop, evalExpr, frame, lookup, offset, chunk, phase, headings, v0, byte,
      scanBytes, loopOut]
  | succ n ih =>
    intro o p h g bv len hh
    have inside : o < bs.length := by omega
    have drop : bs.drop o = bs[o] :: bs.drop (o + 1) := List.drop_eq_getElem_cons inside
    generalize hk : g + 10 * n + 19 = k
    have fuel : g + 10 * (n + 1) + 10 = k + 1 := by omega
    have body := body_step bs p h o (g + 10 * n + 11) bv inside small hh
    rw [show g + 10 * n + 11 + 8 = k by omega] at body
    have nil : ∀ ls, exec k [] ls = .ok (.next, ls) := exec_nil_pos (by omega)
    rw [fuel, drop]
    cases hs : step p h bs[o] with
    | none =>
      refine ⟨bv, ?_⟩
      simp [exec, stmtStep, andThen, scanLoop, loop_test, inside, body, hs, scanBytes, loopOut]
    | some r =>
      obtain ⟨p', h'⟩ := r
      have hh' := step_bound hh hs
      obtain ⟨bv', rest⟩ := ih (o + 1) p' h' (g + 9) (.num bs[o]) (by omega) hh'
      rw [show g + 9 + 10 * n + 10 = k by omega] at rest
      refine ⟨bv', ?_⟩
      have tail : scanBytes (bs[o] :: bs.drop (o + 1)) p h = scanBytes (bs.drop (o + 1)) p' h' := by
        simp [scanBytes, hs]
      rw [tail]
      cases hr : scanBytes (bs.drop (o + 1)) p' h' with
      | none =>
        rw [hr] at rest
        simp only [scanLoop, loopOut] at rest
        by_cases c : bs[o] = 10 ∨ (bs[o] = 35 ∧ p = 0) <;>
        simp [exec, stmtStep, andThen, scanLoop, loop_test, inside, body, hs, c, rest, loopOut, matchesLabel]
      | some r =>
        rw [hr] at rest
        simp only [scanLoop, loopOut] at rest
        by_cases c : bs[o] = 10 ∨ (bs[o] = 35 ∧ p = 0) <;>
        simp [exec, stmtStep, andThen, scanLoop, loop_test, inside, body, hs, c, rest, loopOut, matchesLabel, nil]

def scanBody : List Stmt := [
    .checkBytes chunk, .checkU32 phase, .checkU32 headings,
    .declare [v0, offset, byte],
    .assign offset (.lit 0),
    scanLoop,
    returnStmt]

theorem expected_eq : expected = ⟨[⟨scanName, [chunk, phase, headings], scanBody⟩],
    [(scanName, scanExport)]⟩ := rfl

theorem prologue (bs : List Nat) (p h k : Nat) (small : bs.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    exec (k + 5) scanBody [(chunk, .bytes bs), (phase, .num p), (headings, .num h)] =
      exec k [scanLoop, returnStmt] (frame bs p h 0 .undef) := by
  have hp' : p ≤ 4294967295 := hp
  have hh' : h ≤ 4294967295 := hh
  have small' : bs.length ≤ 4294967295 := small
  simp (config := {decide := true}) only [scanBody, exec, stmtStep, andThen, declare, declared, lookup, store,
      evalExpr, chunk, phase, headings, offset, byte, v0, u32Max, frame,
      hp', hh', small', ExceptSimp.ok_bind, ExceptSimp.pure_ok, reduceIte, List.any, List.cons_append, List.nil_append]

theorem finish (bs : List Nat) (p h k : Nat) (bv : Value) :
    exec (k + 1) [returnStmt] (frame bs p h bs.length bv) =
      .ok (.ret (.record [(phase, .num p), (headings, .num h)]), frame bs p h bs.length bv) := by
  simp (config := {decide := true}) [exec, stmtStep, andThen, returnStmt, evalExpr, frame, lookup, phase, headings, chunk, v0, offset, byte]

theorem call_expected (fuel : Nat) (a b c : Value) :
    call fuel expected scanExport [a, b, c] =
      (do let (.ret v, _) ← exec fuel scanBody [(chunk, a), (phase, b), (headings, c)]
            | .error .stuck
          pure v) := rfl

/-- The reference program computes `scanBytes` for every byte list and valid
initial state; overflow of the heading count is a thrown JavaScript error.
Any fuel above the stated linear bound gives the same result. -/
theorem expected_scan (bs : List Nat) (p h g : Nat) (small : bs.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    call (g + 10 * bs.length + 20) expected scanExport [.bytes bs, .num p, .num h] =
      resultValue (scanBytes bs p h) := by
  obtain ⟨bv', loop⟩ := loop_spec bs small bs.length 0 p h (g + 5) .undef (by omega) hh
  rw [show g + 5 + 10 * bs.length + 10 = (g + 10 * bs.length + 13) + 2 by omega] at loop
  simp only [List.drop_zero] at loop
  rw [call_expected, show g + 10 * bs.length + 20 = ((g + 10 * bs.length + 13) + 2) + 5 by omega,
    prologue bs p h _ small hp hh, exec_split, loop]
  cases hr : scanBytes bs p h with
  | none => rfl
  | some r =>
    obtain ⟨p', h'⟩ := r
    simp [loopOut, andThen, finish, resultValue]
/-! ## Certified module text -/

/-- Parse the module text and call its `scan` export. Rejected text is stuck. -/
def execute (text : String) (fuel : Nat) (args : List Value) : Except Fault Value :=
  match parseModule text with
  | none => .error .stuck
  | some m => call fuel m scanExport args

theorem certified_spec (text : String) (parsed : parseModule text = some expected)
    (bs : List Nat) (p h g : Nat) (small : bs.length ≤ u32Max) (hp : p ≤ u32Max)
    (hh : h ≤ u32Max) :
    execute text (g + 10 * bs.length + 20) [.bytes bs, .num p, .num h] =
      resultValue (scanBytes bs p h) := by
  unfold execute
  rw [parsed]
  exact expected_scan bs p h g small hp hh

end ScannerJs

#print axioms ScannerJs.expected_scan
