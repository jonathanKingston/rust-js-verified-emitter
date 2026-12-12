import JsDispatch
import ScannerSpec

/-! Reference dispatch AST for the standalone LLBC unit. Each slot is local
to its block. The numeric slots are the indices of incoming array
elements followed by successive declarations, including dead bindings. -/
namespace SharedScanner
open JsLoops JsDispatch ScannerJs

def forward (size dest : Nat) : Block :=
  ⟨size, [], .jump ⟨dest, List.range size⟩⟩

def lookupBlock : Block :=
  ⟨7, [.copy 3, .copy 7, .copy 0, .indexGuard 8, .load 9 10, .copy 11,
       .lit 1, .add 3 13, .copy 14, .lit 10, .eq 12 16],
    .branch 17 ⟨8, [0, 1, 2, 15, 4, 12, 14, 9, 11]⟩
               ⟨19, [0, 1, 2, 15, 4, 12, 14, 9, 11, 12]⟩⟩

def program : Program := [
  -- 0..2: initialize offset and enter the loop.
  forward 3 1,
  ⟨3, [.lit 0, .copy 3], .jump ⟨2, [0, 1, 2, 4]⟩⟩,
  forward 4 3,
  -- 3..5: read the view length and choose lookup or return.
  ⟨4, [.copy 3, .copy 4, .copy 0, .length 6, .lt 5 7],
    .branch 8 ⟨4, [0, 1, 2, 3, 8, 5, 7]⟩ ⟨5, [0, 1, 2, 3, 8, 5, 7]⟩⟩,
  forward 7 6,
  forward 7 7,
  -- 6..8: checked index, byte, checked increment, LF and final pair.
  lookupBlock,
  ⟨7, [.copy 1, .copy 2], .ret 7 8⟩,
  ⟨9, [.lit 0, .copy 9], .jump ⟨2, [0, 10, 2, 3]⟩⟩,
  -- 9..10: phase tests for hash and space.
  ⟨9, [.copy 1, .lit 0, .eq 9 10],
    .branch 11 ⟨12, [0, 1, 2, 3, 4, 5, 6, 11, 9, 7, 8]⟩
               ⟨13, [0, 1, 2, 3, 4, 5, 6, 11, 9, 7, 8]⟩⟩,
  ⟨9, [.copy 1, .lit 1, .eq 9 10],
    .branch 11 ⟨14, [0, 1, 2, 3, 4, 5, 6, 11, 9, 7, 8]⟩
               ⟨15, [0, 1, 2, 3, 4, 5, 6, 11, 9, 7, 8]⟩⟩,
  -- 11..18: update state and transfer to the loop header.
  forward 9 16,
  ⟨11, [.lit 1, .copy 11], .jump ⟨2, [0, 12, 2, 3]⟩⟩,
  ⟨11, [], .jump ⟨17, [0, 1, 2, 3, 4, 5, 6, 9, 10]⟩⟩,
  ⟨11, [.lit 1, .add 2 11, .copy 12], .jump ⟨18, [0, 1, 13, 3, 4, 5, 6, 7, 9, 10]⟩⟩,
  ⟨11, [], .jump ⟨18, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10]⟩⟩,
  ⟨9, [.lit 2, .copy 9], .jump ⟨2, [0, 10, 2, 3]⟩⟩,
  forward 9 16,
  ⟨10, [], .jump ⟨16, [0, 1, 2, 3, 4, 5, 6, 8, 9]⟩⟩,
  -- 19..20: remaining byte tests after LF.
  ⟨10, [.lit 35, .eq 9 10], .branch 11 ⟨9, List.range 9⟩ ⟨20, List.range 10⟩⟩,
  ⟨10, [.lit 32, .eq 9 10], .branch 11 ⟨10, List.range 9⟩ ⟨11, List.range 9⟩⟩]

set_option maxHeartbeats 400000

def start (bs : List Nat) (p h o : Nat) : Frame := [.bytes bs, .num p, .num h, .num o]
def checked (bs : List Nat) (p h o : Nat) (test : Bool) : Frame :=
  [.bytes bs, .num p, .num h, .num o, .bool test, .num o, .num bs.length]

theorem lengthTest (bs : List Nat) (p h o : Nat) :
    dispatch program 3 (start bs p h o) =
      .ok (.cont (if o < bs.length then 4 else 5) (checked bs p h o (decide (o < bs.length)))) := by
  change Edge.eval _ (if decide (o < bs.length) then _ else _) = _
  by_cases inside : o < bs.length <;> simp only [inside, decide_true, decide_false, ite_true, ite_false] <;> rfl

def loaded (bs : List Nat) (p h o b : Nat) : Frame :=
  [.bytes bs, .num p, .num h, .num (o + 1), .bool true, .num b, .num (o + 1), .bytes bs, .num b]

theorem indexCopies (bs : List Nat) (p h o : Nat) (e : Exit) (ops : List Op) :
    evalBody e (.copy 3 :: .copy 7 :: .copy 0 :: ops) (checked bs p h o true) =
    evalBody e ops (checked bs p h o true ++ [.num o, .num o, .bytes bs]) := rfl

theorem indexCheck (bs : List Nat) (p h o : Nat) (e : Exit) (ops : List Op)
    (cap : o < u32Max) :
    evalBody e (.indexGuard 8 :: ops) (checked bs p h o true ++ [.num o, .num o, .bytes bs]) =
    evalBody e ops (checked bs p h o true ++ [.num o, .num o, .bytes bs, .num o]) := by
  rw [evalBody]
  have guard : Op.eval (checked bs p h o true ++ [.num o, .num o, .bytes bs]) (.indexGuard 8) =
    .ok (.num o) := by
    change (if o < u32Max then Except.ok (Value.num o) else .error Fault.thrown) = _
    rw [ite_eq_left cap]
  rw [guard]
  rfl

theorem fetch (bs : List Nat) (p h o : Nat) (e : Exit) (ops : List Op) (inside : o < bs.length)
    (cap : o < u32Max) :
    evalBody e (.load 9 10 :: .copy 11 :: .lit 1 :: .add 3 13 :: ops)
      (checked bs p h o true ++ [.num o, .num o, .bytes bs, .num o]) =
    evalBody e ops (checked bs p h o true ++ [.num o, .num o, .bytes bs, .num o,
      .num bs[o], .num bs[o], .num 1, .num (o + 1)]) := by
  have bound : o + 1 ≤ u32Max := cap
  have one : 1 ≤ u32Max := by decide
  change (if o ≤ u32Max ∧ 1 ≤ u32Max then
          if o + 1 ≤ u32Max then Except.ok (.num (o + 1) : Value) else .error Fault.thrown
        else .error .stuck) >>= _ = _
  rw [ite_eq_left ⟨Nat.le_of_lt cap, one⟩, ite_eq_left bound, List.getElem?_eq_getElem inside]
  rfl

theorem load (bs : List Nat) (p h o : Nat) (inside : o < bs.length) (small : bs.length ≤ u32Max) :
    dispatch program 6 (checked bs p h o true) =
      if bs[o] = 10 then .ok (.cont 8 (loaded bs p h o bs[o]))
      else .ok (.cont 19 (loaded bs p h o bs[o] ++ [.num bs[o]])) := by
  have cap : o < u32Max := Nat.lt_of_lt_of_le inside small
  rw [dispatch, show program[6]? = some lookupBlock from rfl]
  simp only [lookupBlock, show (checked bs p h o true).length = 7 from rfl, ite_true]
  rw [indexCopies, indexCheck _ _ _ _ _ _ cap, fetch _ _ _ _ _ _ inside cap]
  change Edge.eval _ (if (bs[o] == 10) then _ else _) = _
  by_cases lf : bs[o] = 10 <;> simp only [beq_iff_eq, lf,
    ite_true, ite_false] <;> rfl

theorem hashPath (bs : List Nat) (p h o b k : Nat) :
    run program (k + 4) 9 (loaded bs p h o b) =
    if p = 0 then run program (k + 2) 2 (start bs 1 h (o + 1))
    else run program k 2 (start bs 2 h (o + 1)) := by
  rw [run]
  change (Edge.eval _ (if p == 0 then _ else _) >>= _) = _
  by_cases zero : p = 0 <;> simp only [beq_iff_eq, zero, ite_true, ite_false] <;> rfl

theorem countPath (bs : List Nat) (h o b k : Nat) (hh : h ≤ u32Max) :
    run program (k + 3) 14
      [.bytes bs, .num 1, .num h, .num (o + 1), .bool true, .num b, .num (o + 1),
       .bool true, .num 1, .bytes bs, .num b] =
    if h + 1 ≤ u32Max then run program k 2 (start bs 2 (h + 1) (o + 1))
    else .error .thrown := by
  have one : 1 ≤ u32Max := by decide
  rw [run]
  change (((if h ≤ u32Max ∧ 1 ≤ u32Max then
          if h + 1 ≤ u32Max then Except.ok (Value.num (h + 1)) else .error Fault.thrown
        else .error .stuck) >>= (_ : Value → Except Fault JsDispatch.Flow)) >>= _) = _
  rw [ite_eq_left ⟨hh, one⟩]
  split <;> rfl

theorem spacePath (bs : List Nat) (p h o b k : Nat) (hh : h ≤ u32Max) :
    run program (k + 4) 10 (loaded bs p h o b) =
    if p = 1 then
      if h + 1 ≤ u32Max then run program k 2 (start bs 2 (h + 1) (o + 1))
      else .error .thrown
    else run program k 2 (start bs 2 h (o + 1)) := by
  rw [run]
  change (Edge.eval _ (if p == 1 then _ else _) >>= _) = _
  by_cases one : p = 1
  · subst p
    exact countPath bs h o b k hh
  · simp only [beq_iff_eq, one, ite_false]
    rfl

theorem spaceTest (bs : List Nat) (p h o b k : Nat) :
    run program (k + 5) 20 (loaded bs p h o b ++ [.num b]) =
    if b = 32 then run program (k + 4) 10 (loaded bs p h o b)
    else run program (k + 2) 2 (start bs 2 h (o + 1)) := by
  rw [run]
  change (Edge.eval _ (if b == 32 then _ else _) >>= _) = _
  by_cases eq : b = 32 <;> simp only [beq_iff_eq, eq, ite_true, ite_false] <;> rfl

theorem hashTest (bs : List Nat) (p h o b k : Nat) :
    run program (k + 6) 19 (loaded bs p h o b ++ [.num b]) =
    if b = 35 then run program (k + 5) 9 (loaded bs p h o b)
    else run program (k + 5) 20 (loaded bs p h o b ++ [.num b]) := by
  rw [run]
  change (Edge.eval _ (if b == 35 then _ else _) >>= _) = _
  by_cases eq : b = 35 <;> simp only [beq_iff_eq, eq, ite_true, ite_false] <;> rfl

/-- A successful byte consumes at most ten trips through the dispatch loop.
On overflow no later edge (including the next length test) executes. -/
theorem iteration (bs : List Nat) (p h o k : Nat) (inside : o < bs.length)
    (small : bs.length ≤ u32Max) (hh : h ≤ u32Max) :
    ∃ spare, run program (k + 10) 2 (start bs p h o) =
      match step p h bs[o] with
      | some (p', h') => run program (k + spare) 2 (start bs p' h' (o + 1))
      | none => .error .thrown := by
  change ∃ spare : Nat, run program (k + 9) 3 (start bs p h o) = _
  rw [run, lengthTest, ite_eq_left inside, decide_eq_true inside]
  change ∃ spare : Nat, run program (k + 7) 6 (checked bs p h o true) = _
  rw [run, load bs p h o inside small]
  by_cases lf : bs[o] = 10
  · refine ⟨5, ?_⟩
    rw [ite_eq_left lf, step, ite_eq_left lf]
    rfl
  rw [ite_eq_right lf, step, ite_eq_right lf]
  change ∃ spare : Nat, run program (k + 6) 19 (loaded bs p h o bs[o] ++ [.num bs[o]]) = _
  rw [hashTest]
  by_cases hashByte : bs[o] = 35
  · have different : bs[o] ≠ 32 := by omega
    rw [ite_eq_left hashByte, hashPath _ _ _ _ _ (k + 1)]
    by_cases zero : p = 0
    · exact ⟨3, by rw [ite_eq_left zero, ite_eq_left ⟨hashByte, zero⟩]⟩
    · refine ⟨1, ?_⟩
      simp only [zero, different, and_false, false_and, ite_false]
  rw [ite_eq_right hashByte, spaceTest]
  by_cases spaceByte : bs[o] = 32
  · refine ⟨0, ?_⟩
    rw [ite_eq_left spaceByte, spacePath _ _ _ _ _ _ hh]
    simp only [spaceByte, true_and]
    split
    · split <;> rfl
    · rfl
  · refine ⟨2, ?_⟩
    simp only [spaceByte, hashByte, false_and, ite_false]

def pair : Option (Nat × Nat) → Except Fault (Value × Value)
  | some (p, h) => .ok (.num p, .num h)
  | none => .error .thrown

theorem loop (bs : List Nat) (small : bs.length ≤ u32Max) :
    ∀ n o p h k : Nat, o + n = bs.length → h ≤ u32Max →
      run program (k + 10 * n + 4) 2 (start bs p h o) =
        pair (scanBytes (bs.drop o) p h) := by
  intro n
  induction n with
  | zero =>
    intro o p h k len _
    have : o = bs.length := by omega
    subst o
    change run program (k + 3) 3 (start bs p h bs.length) = _
    rw [run, lengthTest]
    simp only [Nat.lt_irrefl, ite_false, decide_false, List.drop_length, scanBytes]
    rfl
  | succ n ih =>
    intro o p h k len hh
    have inside : o < bs.length := by omega
    obtain ⟨spare, iter⟩ := iteration bs p h o (k + 10 * n + 4) inside small hh
    rw [show k + 10 * (n + 1) + 4 = k + 10 * n + 4 + 10 by omega, iter,
      List.drop_eq_getElem_cons inside, scanBytes]
    cases hs : step p h bs[o] with
    | none => rfl
    | some r =>
      obtain ⟨p', h'⟩ := r
      have tail := ih (o + 1) p' h' (k + spare) (by omega) (step_bound hh hs)
      rw [show k + spare + 10 * n + 4 = k + 10 * n + 4 + spare by omega] at tail
      exact tail

/-- The fixed ABI wrapper guards the view before either scalar and only
projects the returned pair on normal termination. -/
def entry (fuel : Nat) (view phaseArg countArg : Value) : Except Fault Value := do
  let .bytes bs := view | .error .thrown
  if bs.length > u32Max then .error .thrown else
    let .num p := phaseArg | .error .thrown
    if p > u32Max then .error .thrown else
      let .num h := countArg | .error .thrown
      if h > u32Max then .error .thrown else do
        let (a, b) ← run program fuel 0 [view, phaseArg, countArg]
        return .record [(phase, a), (headings, b)]

theorem expected_scan (bs : List Nat) (p h k : Nat) (small : bs.length ≤ u32Max)
    (hp : p ≤ u32Max) (hh : h ≤ u32Max) :
    entry (k + 10 * bs.length + 6) (.bytes bs) (.num p) (.num h) =
    resultValue (scanBytes bs p h) := by
  have result := loop bs small bs.length 0 p h k (by omega) hh
  rw [List.drop_zero] at result
  have init : run program (k + 10 * bs.length + 6) 0 [.bytes bs, .num p, .num h] =
      run program (k + 10 * bs.length + 4) 2 (start bs p h 0) := rfl
  simp only [entry, Nat.not_lt.mpr small, Nat.not_lt.mpr hp, Nat.not_lt.mpr hh,
    ite_false, init, result]
  cases scanBytes bs p h with
  | none => rfl
  | some r => obtain ⟨_, _⟩ := r; rfl

end SharedScanner
#print axioms SharedScanner.expected_scan
