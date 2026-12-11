import Scanner
import ScannerJs
import ScannerBounds

/-!
Connects the byte-level state machine `ScannerJs.scanBytes` to the Aeneas model
of `src/scanner.rs`. Composed with the scanner certificate, this proves that the
shipped JavaScript implements `MarkdownModel.scan` for every chunk and state.
-/
set_option Aeneas.customDoElab false

namespace ScannerValidation
open Aeneas Aeneas.Std MarkdownModel JsLoops

theorem add_ok' (x y : U32) (h : x.val + y.val ≤ U32.max) :
    ∃ z : U32, (x + y : Result U32) = Result.ok z ∧ z.val = x.val + y.val := by
  have e := UScalar.add_equiv x y
  revert e
  cases hr : (x + y : Result U32) with
  | ret r => intro e; simp_all
  | vis i k => intro e; simp [UScalar.inBounds] at e; scalar_tac
  | div => intro e; simp at e

theorem add_fail' (x y : U32) (h : U32.max < x.val + y.val) :
    (x + y : Result U32) = Result.fail .integerOverflow := by
  show UScalar.add x y = _
  have : ¬ (x.val + y.val < 4294967296) := by scalar_tac
  simp [UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, this]

theorem index_ok (chunk : Slice U8) (i : Usize) (h : i.val < chunk.length) :
    chunk.index_usize i = .ok chunk.val[i.val] := by
  have : i.val < chunk.val.length := h
  simp [Slice.index_usize, List.getElem?_eq_getElem this]


theorem loop_unfold (chunk : Slice U8) (p h o : U32) :
    scan_loop chunk p h o = (do
      let r ← scan_loop.body chunk p h o
      match r with
      | .cont (p, h, o) => scan_loop chunk p h o
      | .done x => .ok x) := by
  conv_lhs => unfold scan_loop; rw [loop.eq_def]
  congr 1
  funext r
  rcases r with ⟨p, h, o⟩ | x <;> rfl

set_option linter.unusedSimpArgs false in
theorem body_spec (chunk : Slice U8) (p h o : U32) (inside : o.val < chunk.length)
    (small : chunk.length ≤ U32.max) :
    match ScannerJs.step p.val h.val (chunk.val[o.val]'inside).val with
    | some (a, b) => ∃ p' h' o' : U32, scan_loop.body chunk p h o = .ok (.cont (p', h', o')) ∧
        p'.val = a ∧ h'.val = b ∧ o'.val = o.val + 1
    | none => scan_loop.body chunk p h o = .fail .integerOverflow := by
  have hlt : UScalar.cast .Usize o < chunk.len := by scalar_tac
  have hi : (UScalar.cast .Usize o).val = o.val := by scalar_tac
  obtain ⟨o', ho', ho'v⟩ := add_ok' o 1#u32 (by scalar_tac)
  have idx := index_ok chunk (UScalar.cast .Usize o) (by scalar_tac)
  simp only [hi] at idx
  simp only [scan_loop.body, lift, bind_ok, hlt, ite_true, idx, ho']
  have o1 : o'.val = o.val + 1 := by simp [ho'v]
  generalize (chunk.val[o.val]'inside) = b
  by_cases b10 : b.val = 10
  · have e : b = (10#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [b10]; rfl)
    subst e
    simp only [ScannerJs.step, u32Max, b10, ite_true]
    exact ⟨_, _, _, rfl, rfl, rfl, o1⟩
  by_cases b35 : b.val = 35
  · have e : b = (35#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [b35]; rfl)
    subst e
    by_cases p0 : p.val = 0
    · have : p = 0#u32 := by scalar_tac
      simp only [ScannerJs.step, u32Max, b35, p0, this]
      exact ⟨_, _, _, rfl, rfl, rfl, o1⟩
    · have : p ≠ 0#u32 := by scalar_tac
      simp only [ScannerJs.step, u32Max, b35, p0, this]
      exact ⟨_, _, _, rfl, rfl, rfl, o1⟩
  by_cases b32 : b.val = 32
  · have e : b = (32#8#uscalar : U8) := UScalar.eq_of_val_eq (by rw [b32]; rfl)
    subst e
    by_cases p1 : p.val = 1
    · have : p = 1#u32 := by scalar_tac
      by_cases room : h.val + 1 ≤ 4294967295
      · obtain ⟨h', hh', hh'v⟩ := add_ok' h 1#u32 (by scalar_tac)
        simp only [ScannerJs.step, u32Max, b32, p1, this, room, hh', bind_ok]
        exact ⟨_, _, _, rfl, rfl, by simp [hh'v], o1⟩
      · have v32 : (32#8#uscalar : U8).val = 32 := rfl
        simp [ScannerJs.step, u32Max, v32, this, room, add_fail' h 1#u32 (by scalar_tac)]
    · have : p ≠ 1#u32 := by scalar_tac
      simp only [ScannerJs.step, u32Max, b32, p1, this]
      exact ⟨_, _, _, rfl, rfl, rfl, o1⟩
  · have v10 : (10#8#uscalar : U8).val = 10 := rfl
    have v35 : (35#8#uscalar : U8).val = 35 := rfl
    have v32 : (32#8#uscalar : U8).val = 32 := rfl
    simp only [ScannerJs.step, u32Max, b10, b35, b32, false_and, ite_false]
    split
    · simp [v10] at b10
    · simp [v35] at b35
    · simp [v32] at b32
    · exact ⟨_, _, _, rfl, rfl, rfl, o1⟩

theorem body_done (chunk : Slice U8) (p h o : U32) (outside : chunk.length ≤ o.val) :
    scan_loop.body chunk p h o = .ok (.done (p, h)) := by
  have hge : ¬ UScalar.cast .Usize o < chunk.len := by scalar_tac
  simp only [scan_loop.body, lift, bind_ok, hge, ite_false]

def bytesOf (chunk : Slice U8) : List Nat := chunk.val.map (·.val)

theorem bytesOf_length (chunk : Slice U8) : (bytesOf chunk).length = chunk.length := by
  simp [bytesOf, Slice.length]

/-- How an Aeneas loop result corresponds to a `scanBytes` result. -/
def LoopRel (r : Result (U32 × U32)) : Option (Nat × Nat) → Prop
  | some (x, y) => ∃ a b : U32, r = .ok (a, b) ∧ a.val = x ∧ b.val = y
  | none => r = .fail .integerOverflow

theorem loop_rel (chunk : Slice U8) (small : chunk.length ≤ U32.max) :
    ∀ (n : Nat) (p h o : U32), o.val + n = chunk.length →
      LoopRel (scan_loop chunk p h o)
        (ScannerJs.scanBytes ((bytesOf chunk).drop o.val) p.val h.val) := by
  intro n
  induction n with
  | zero =>
    intro p h o len
    have drop : (bytesOf chunk).drop o.val = [] := by
      apply List.drop_of_length_le
      rw [bytesOf_length]
      exact Nat.le_of_eq (by simpa using len.symm)
    rw [loop_unfold, body_done chunk p h o (Nat.le_of_eq (by simpa using len.symm)), bind_tc_ok, drop]
    exact ⟨p, h, rfl, rfl, rfl⟩
  | succ n ih =>
    intro p h o len
    have inside : o.val < chunk.length := by omega
    have inside' : o.val < (bytesOf chunk).length := by rw [bytesOf_length]; exact inside
    have drop : (bytesOf chunk).drop o.val =
        (chunk.val[o.val]'inside).val :: (bytesOf chunk).drop (o.val + 1) := by
      rw [List.drop_eq_getElem_cons inside']
      simp [bytesOf]
    have spec := body_spec chunk p h o inside small
    rw [drop, loop_unfold]
    revert spec
    cases hs : ScannerJs.step p.val h.val (chunk.val[o.val]'inside).val with
    | none =>
      intro spec
      rw [spec, bind_tc_fail]
      simp [LoopRel, ScannerJs.scanBytes, hs]
    | some r =>
      obtain ⟨a, b⟩ := r
      intro spec
      obtain ⟨p', h', o', hb, hp', hh', ho'⟩ := spec
      rw [hb, bind_tc_ok]
      have next := ih p' h' o' (by omega)
      rw [ho', hp', hh'] at next
      simpa [ScannerJs.scanBytes, hs] using next

/-- The JavaScript view of a model result: the returned record, a thrown
exception for a panic, and a stuck evaluation for divergence. -/
def toJs (r : Result ScanState) : Except Fault Value :=
  match r.match with
  | .ok s => .ok (.record [(ScannerJs.phase, .num s.phase.val), (ScannerJs.headings, .num s.headings.val)])
  | .vis _ _ => .error .thrown
  | .div => .error .stuck

theorem model_spec (chunk : Slice U8) (p h : U32) (small : chunk.length ≤ U32.max) :
    toJs (scan chunk p h) = ScannerJs.resultValue (ScannerJs.scanBytes (bytesOf chunk) p.val h.val) := by
  have rel := loop_rel chunk small chunk.length p h 0#u32 (by simp)
  rw [show (0#u32 : U32).val = 0 from rfl, List.drop_zero] at rel
  revert rel
  cases hr : ScannerJs.scanBytes (bytesOf chunk) p.val h.val with
  | none =>
    intro rel
    simp [LoopRel] at rel
    simp [scan, rel, toJs, ScannerJs.resultValue]
  | some r =>
    obtain ⟨x, y⟩ := r
    intro rel
    obtain ⟨a, b, ha, hx, hy⟩ := rel
    simp [scan, ha, toJs, ScannerJs.resultValue, hx, hy]

/-- The scanner reference program implements the Aeneas model for every chunk
of at most `u32::MAX` bytes and every `u32` state. -/
theorem expected_implements_model (chunk : Slice U8) (p h : U32) (fuel : Nat)
    (small : chunk.length ≤ U32.max) :
    call (fuel + 10 * chunk.length + 20) ScannerJs.expected ScannerJs.scanExport
        [.bytes (bytesOf chunk), .num p.val, .num h.val] = toJs (scan chunk p h) := by
  rw [model_spec chunk p h small, ← bytesOf_length]
  exact ScannerJs.expected_scan _ _ _ fuel (by rw [bytesOf_length]; unfold u32Max; scalar_tac)
    (by unfold u32Max; scalar_tac) (by unfold u32Max; scalar_tac)

theorem certified_model (text : String) (parsed : ScannerJs.parseModule text = some ScannerJs.expected)
    (chunk : Slice U8) (p h : U32) (fuel : Nat) (small : chunk.length ≤ U32.max) :
    ScannerJs.execute text (fuel + 10 * chunk.length + 20)
        [.bytes (bytesOf chunk), .num p.val, .num h.val] = toJs (scan chunk p h) := by
  unfold ScannerJs.execute
  rw [parsed]
  exact expected_implements_model chunk p h fuel small

/-- Composed with the existing Aeneas bounds proof: a valid phase stays valid. -/
theorem certified_bounded (text : String)
    (parsed : ScannerJs.parseModule text = some ScannerJs.expected)
    (chunk : Slice U8) (p h : U32) (fuel : Nat) (small : chunk.length ≤ U32.max)
    (valid : p.val ≤ 2) (room : h.val + chunk.length ≤ U32.max) :
    ∃ p' h' : Nat, p' ≤ 2 ∧ ScannerJs.execute text (fuel + 10 * chunk.length + 20)
        [.bytes (bytesOf chunk), .num p.val, .num h.val] =
      .ok (.record [(ScannerJs.phase, .num p'), (ScannerJs.headings, .num h')]) := by
  have bounded := scan_bounded chunk p h valid room
  rw [certified_model text parsed chunk p h fuel small]
  cases hr : scan chunk p h with
  | ret s =>
    rw [hr] at bounded
    exact ⟨s.phase.val, s.headings.val, (WP.spec_ok s).mp bounded, by
      show toJs (Result.ok s) = _
      simp [toJs]⟩
  | vis e k => rw [hr] at bounded; exact absurd bounded (by simp [WP.spec_vis])
  | div => rw [hr] at bounded; exact absurd bounded (by simp [WP.spec_div])

end ScannerValidation

#print axioms ScannerValidation.certified_model
#print axioms ScannerValidation.certified_bounded
