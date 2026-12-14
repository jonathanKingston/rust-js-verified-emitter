import AeneasJsCoreSound

/-!
# A wider reading of Aeneas scalar trees

`AeneasJsCoreScalar.toTree` reads Aeneas locals one for one as JavaScript
locals. Emitted code does not always keep every Aeneas local: a pure step
(a cast, a slice length) is inlined where it is used. `readT` reads a tree with
an environment that maps each Aeneas local to a JsCore expression, so a pure
`let` is substituted and only effectful steps (checked arithmetic, a byte read)
become JavaScript locals. It also reads `u8` and `usize` values, casts that keep
the value (to `u32` or `usize`), byte-slice lengths and byte reads.

`readT_sound` is proved once for every tree. Values are related by `Enc`: a
number is the same JavaScript number, a byte slice is a reference to a heap
cell holding the same bytes. A failure other than `undef` and an out-of-bounds
read is a JavaScript panic. An out-of-bounds read is left without a claim:
JsCore (like JavaScript) has no checked index, so emitted code is only sound
there if it guards the read itself.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace AeneasJsCoreRead
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym

abbrev AValue := AeneasScalar.Value

/-! ## Values -/

/-- The number a `u32`, `u8` or `usize` value stands for. -/
def numOf : AValue → Option Nat
  | .uint x => some x.val
  | .byte x => some x.val
  | .usize x => some x.val
  | _ => none

/-- How an Aeneas value is seen by JavaScript. -/
def Enc (ctx : Ctx) : AValue → Value → Prop
  | .uint x, w => w = .num x.val
  | .byte x, w => w = .num x.val
  | .usize x, w => w = .num x.val ∧ (x.val : Int) ≤ u32Max
  | .boolean b, w => w = .bool b
  | .bytes s, w => ∃ a, w = .ref a ∧ ctx.heap[a]? = some (.bytes (s.val.map (·.val))) ∧
      (s.val.length : Int) ≤ u32Max
  | _, _ => False

theorem enc_num {ctx : Ctx} {v : AValue} {w : Value} {n : Nat} (he : Enc ctx v w) (hn : numOf v = some n) :
    w = .num n := by
  cases v <;> simp [numOf] at hn <;> simp [Enc] at he <;> subst hn
  all_goals first | exact he | exact he.1

/-! ## Expressions -/

/-- Read an Aeneas expression; Aeneas local `i` is `env[i]`. -/
def readE (env : List SExpr) : AeneasScalar.ScalarExpr → Option SExpr
  | .param i => some (.param i)
  | .local i => env[i]?
  | .literal v => some (.lit v.val)
  | .byteLiteral v => some (.lit v.val)
  | .boolean b => some (.boolean b)
  | .less a b => return .less (← readE env a) (← readE env b)
  | .greater a b => return .greater (← readE env a) (← readE env b)
  | .lessEqual a b => return .lessEq (← readE env a) (← readE env b)
  | .greaterEqual a b => return .greaterEq (← readE env a) (← readE env b)
  | .equal a b => return .equal (← readE env a) (← readE env b)
  | .different a b => return .different (← readE env a) (← readE env b)
  | .not a => return .not (← readE env a)
  | .cast .usize a => readE env a
  | .cast .u32 a => readE env a
  | .byteSliceLength (.param i) => some (.byteLen i)
  | _ => none

/-- The arguments seen from JavaScript. -/
def ArgsRel (ctx : Ctx) (P : List AValue) : Prop :=
  ∀ (i : Nat) v, P[i]? = some v → ∃ w, ctx.args[i]? = some w ∧ Enc ctx v w

/-- The Aeneas locals seen through the environment. -/
def LocalsRel (ctx : Ctx) (JL : List Value) (env : List SExpr) (L : List AValue) : Prop :=
  env.length = L.length ∧ ∀ (i : Nat) v s, L[i]? = some v → env[i]? = some s →
    ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w

theorem less_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.less a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n < m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem greater_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.greater a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n > m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem lessEqual_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.lessEqual a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n ≤ m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem greaterEqual_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.greaterEqual a b) = some r) :
    ∃ va vb n m, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      numOf va = some n ∧ numOf vb = some m ∧ r = .boolean (decide (n ≥ m)) := by
  simp only [AeneasScalar.evalExpr] at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i x y hx hy
       refine ⟨_, _, _, _, hx, hy, rfl, rfl, ?_⟩
       simp only [Option.some.injEq] at h
       subst h
       simp [UScalar.lt_equiv, UScalar.le_equiv, GT.gt, GE.ge])

theorem equal_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.equal a b) = some r) :
    ∃ va vb q, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      AeneasScalar.equalValues va vb = some q ∧ r = .boolean q := by
  simp only [AeneasScalar.evalExpr] at h
  cases ha : AeneasScalar.evalExpr P L a <;> cases hb : AeneasScalar.evalExpr P L b <;>
    simp [ha, hb, Bind.bind, Option.bind] at h
  rename_i va vb
  cases hq : AeneasScalar.equalValues va vb <;> simp [hq, Pure.pure] at h
  exact ⟨va, vb, _, rfl, rfl, hq, h.symm⟩

theorem different_cases {P L : List AValue} {a b : AeneasScalar.ScalarExpr} {r : AValue}
    (h : AeneasScalar.evalExpr P L (.different a b) = some r) :
    ∃ va vb q, AeneasScalar.evalExpr P L a = some va ∧ AeneasScalar.evalExpr P L b = some vb ∧
      AeneasScalar.equalValues va vb = some q ∧ r = .boolean !q := by
  simp only [AeneasScalar.evalExpr] at h
  cases ha : AeneasScalar.evalExpr P L a <;> cases hb : AeneasScalar.evalExpr P L b <;>
    simp [ha, hb, Bind.bind, Option.bind] at h
  rename_i va vb
  cases hq : AeneasScalar.equalValues va vb <;> simp [hq, Pure.pure] at h
  exact ⟨va, vb, _, rfl, rfl, hq, h.symm⟩

theorem equal_enc {ctx : Ctx} {va vb : AValue} {wa wb : Value} {q : Bool} (ea : Enc ctx va wa) (eb : Enc ctx vb wb)
    (hq : AeneasScalar.equalValues va vb = some q) (same : Bool) :
    equalValues same (some wa) (some wb) = some (.bool (if same then q else !q)) := by
  cases va <;> cases vb <;> simp [AeneasScalar.equalValues] at hq <;> simp [Enc] at ea eb
  all_goals
    first
    | (obtain ⟨ea, -⟩ := ea; obtain ⟨eb, -⟩ := eb; subst ea eb; subst hq; cases same <;>
        simp [equalValues, UScalar.eq_equiv, Bool.beq_eq_decide_eq])
    | (subst ea eb; subst hq; cases same <;>
        simp [equalValues, UScalar.eq_equiv, Bool.beq_eq_decide_eq])

theorem cmp_enc {ctx : Ctx} {va vb : AValue} {wa wb : Value} {n m : Nat} (op : Int → Int → Bool)
    (ea : Enc ctx va wa) (eb : Enc ctx vb wb) (hn : numOf va = some n) (hm : numOf vb = some m) :
    compareNum op (some wa) (some wb) = some (.bool (op n m)) := by
  rw [enc_num ea hn, enc_num eb hm]; rfl

theorem u32_val_le (x : U32) : (x.val : Int) ≤ u32Max := by
  have := x.hBounds; unfold u32Max; simp [U32.size, UScalarTy.numBits] at this ⊢; omega

theorem cast_usize_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  simp [UScalar.cast_val_eq]; cases System.Platform.numBits_eq <;> simp [*] <;> scalar_tac

theorem cast_u32_u8_val (x : U8) : (UScalar.cast .U32 x).val = x.val := by
  simp [UScalar.cast_val_eq]; scalar_tac

theorem cast_u32_u32_val (x : U32) : (UScalar.cast .U32 x).val = x.val := by
  simp [UScalar.cast_val_eq]

section
variable (ctx : Ctx) (P : List AValue) (JL : List Value) (env : List SExpr) (L : List AValue)

theorem readE_sound (hP : ArgsRel ctx P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AeneasScalar.ScalarExpr) (s : SExpr), readE env e = some s → ∀ v,
      AeneasScalar.evalExpr P L e = some v → ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w
  | .param i, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    obtain ⟨w, hw, ew⟩ := hP i v hv
    exact ⟨w, by simp [evalE, hw], ew⟩
  | .local i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    exact hL.2 i v s hv hs
  | .literal n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .byteLiteral n, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((n.val : Nat) : Int) ≤ u32Max := by have := n.isLt; unfold u32Max; omega
    exact ⟨.num (n.val : Nat), by simp [evalE, this], by simp [Enc]⟩
  | .boolean b, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨_, by simp [evalE], rfl⟩
  | .not a, s, hs, v, hv => by
    cases ha : readE env a <;> simp [readE, ha] at hs
    subst hs
    rename_i sa
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
      obtain ⟨wa, ewa, enc⟩ := readE_sound hP hL a sa ha va hva
      cases va <;> simp [hva] at hv
      subst hv
      simp [Enc] at enc; subst enc
      exact ⟨_, by simp [evalE, ewa], rfl⟩
  | .less a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := less_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_5, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greater a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greater_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_6, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .lessEqual a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := lessEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_7, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greaterEqual a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greaterEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_8, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .equal a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := equal_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_9, ewa, ewb, equal_enc ea eb hq true]; simp
  | .different a b, s, hs, v, hv => by
    cases ha : readE env a <;> cases hb : readE env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := different_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_10, ewa, ewb, equal_enc ea eb hq false]; simp
  | .cast t a, s, hs, v, hv => by
    cases t <;> try (simp [readE] at hs; done)
    all_goals
      simp only [readE] at hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a s hs va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;> subst ea
        all_goals exact ⟨_, ewa, by simp [Enc, cast_u32_u32_val, cast_u32_u8_val, cast_usize_val, u32_val_le]⟩
  | .byteSliceLength x, s, hs, v, hv => by
    cases x <;> try (simp [readE] at hs; done)
    rename_i i
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : P[i]? with
    | none => simp [hpi] at hv
    | some pv =>
      obtain ⟨w, hw, ew⟩ := hP i pv hpi
      cases pv <;> simp [hpi] at hv
      subst hv
      rename_i sl
      obtain ⟨a, rfl, ha, hlen⟩ := ew
      refine ⟨.num sl.val.length, ?_, ?_⟩
      · simp [evalE, bytesOf, hw, ha, hlen]
      · simp [Enc, Slice.len_val, hlen]
  | .unit, _, hs, _, _ => by simp [readE] at hs
  | .record .., _, hs, _, _ => by simp [readE] at hs
  | .field .., _, hs, _, _ => by simp [readE] at hs
  | .vectorEmpty .., _, hs, _, _ => by simp [readE] at hs
  | .enumLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .optionalU32None .., _, hs, _, _ => by simp [readE] at hs
  | .optionalU32Some .., _, hs, _, _ => by simp [readE] at hs
  | .vectorLength .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultOk .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultErr .., _, hs, _, _ => by simp [readE] at hs
  | .strLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordNone .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordSome .., _, hs, _, _ => by simp [readE] at hs
  | .enumTag .., _, hs, _, _ => by simp [readE] at hs
  | .none .., _, hs, _, _ => by simp [readE] at hs
  | .some .., _, hs, _, _ => by simp [readE] at hs

end

end AeneasJsCoreRead
