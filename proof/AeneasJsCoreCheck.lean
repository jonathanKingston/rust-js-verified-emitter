import AeneasJsCoreRead
import AeneasCalls
import AeneasLoop
import JsCoreScalarFuel

/-!
# A relational checker for Aeneas trees against JsCore trees

`AeneasJsCoreRead.readT` turns an Aeneas tree into the one JsCore tree that
emitted code must compute. This file instead checks an Aeneas tree against a
given JsCore tree (`chkT`), which lets one Aeneas step match more than one
JavaScript form, and adds what the scanner needs:

* records: an Aeneas local may hold a record whose fields are JavaScript
  expressions, a field read is resolved while checking, and a returned record
  is a fresh JavaScript object with the field names of the unit's record table;
* loops: an Aeneas loop is a JsCore `loop`, every `continue` a `next` and every
  `done` an `exit` that passes the loop state on unchanged, so the done value
  can be read again from the state after the loop;
* calls to a function whose body is a loop, inlined with its parameters read
  as the caller's argument expressions;
* when the unit allows it (`lax`), a checked Aeneas `u32` addition may be an
  unchecked JavaScript `+`. JavaScript then gives a number above `u32` where
  Rust panics, so an integer overflow carries no claim.

`chkT_sound` is proved once for every tree. Loops are proved by fixpoint
induction (`AeneasLoop.loop_pc`), so they need no measure; JavaScript loop
fuel is existential (`Ev`): every outcome is reached for all large enough fuel.
-/
set_option Aeneas.customDoElab false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

namespace AeneasJsCoreCheck
open Aeneas Aeneas.Std
open JsCore JsCore.Scalar JsCore.Sym
open AeneasJsCoreRead (Enc numOf enc_num equal_enc cmp_enc less_cases greater_cases lessEqual_cases
  greaterEqual_cases equal_cases different_cases cast_usize_val cast_u32_u8_val cast_u32_u32_val u32_val_le
  cast_u8_u32_val cast_u8_u8_val)

abbrev AValue := AeneasScalar.Value
abbrev AExpr := AeneasScalar.ScalarExpr

/-! ## What an Aeneas local is, seen from JavaScript -/

mutual
/-- A record whose fields may be records: a scalar, or a record of these. -/
inductive NRec where
  | val (s : SExpr)
  | node (id : Nat) (fields : NRecs)
inductive NRecs where
  | nil
  | cons (x : NRec) (rest : NRecs)
end
deriving instance DecidableEq for NRec, NRecs
deriving instance Repr for NRec, NRecs

/-- A scalar JavaScript expression, or a record of them. -/
inductive Ent where
  | scalar (s : SExpr)
  | record (id : Nat) (fields : List SExpr)
  /-- Rust's `None`, and `Some` of a scalar. Which one is known on this path. -/
  | none_
  | some_ (s : SExpr)
  /-- A record with a record field (nested records). -/
  | nested (r : NRec)
  /-- Rust's `Ok` and `Err` of a scalar. Which one is known on this path. -/
  | ok_ (s : SExpr)
  | err_ (s : SExpr)
  deriving DecidableEq, Repr

/-- Scalar fields as nested-record leaves. -/
def leafNs : List SExpr → NRecs
  | [] => .nil
  | s :: ss => .cons (.val s) (leafNs ss)

/-- The `k`-th field of a nested record. -/
def nthN : NRecs → Nat → Option NRec
  | .nil, _ => none
  | .cons x _, 0 => some x
  | .cons _ rest, k + 1 => nthN rest k

/-- A parameter or local seen as a nested record (or a scalar leaf). -/
def entNode : Option Ent → Option NRec
  | some (.record id ss) => some (.node id (leafNs ss))
  | some (.nested r) => some r
  | _ => none

/-- A record place: a record parameter or local, or a field of one (which may
itself be a record). -/
def readNode (penv : List Ent) (env : List Ent) : AExpr → Option NRec
  | .param i => entNode penv[i]?
  | .local i => entNode env[i]?
  | .field id k e => match readNode penv env e with
    | some (.node id' fs) => if id' = id then nthN fs k else none
    | _ => none
  | _ => none

/-- Read an Aeneas expression. Parameter `i` is `penv[i]`, local `i` is `env[i]`. -/
def readE (penv : List Ent) (env : List Ent) : AExpr → Option SExpr
  | .param i => match penv[i]? with
    | some (.scalar s) => some s
    | _ => none
  | .local i => match env[i]? with
    | some (.scalar s) => some s
    | _ => none
  | .literal v => some (.lit v.val)
  | .byteLiteral v => some (.lit v.val)
  | .enumLiteral _ tag => some (.lit tag.val)
  | .boolean b => some (.boolean b)
  | .unit => some .undef
  | .less a b => return .less (← readE penv env a) (← readE penv env b)
  | .greater a b => return .greater (← readE penv env a) (← readE penv env b)
  | .lessEqual a b => return .lessEq (← readE penv env a) (← readE penv env b)
  | .greaterEqual a b => return .greaterEq (← readE penv env a) (← readE penv env b)
  | .equal a b => return .equal (← readE penv env a) (← readE penv env b)
  | .different a b => return .different (← readE penv env a) (← readE penv env b)
  | .not a => return .not (← readE penv env a)
  | .cast .usize a => readE penv env a
  | .cast .u32 a => readE penv env a
  | .cast .u8 a => return .rem (← readE penv env a) (.lit 256)
  -- A field-less enum is its discriminant, so `e as u32` reads as `e`.
  | .enumTag _ a => readE penv env a
  | .byteSliceLength (.param i) => match penv[i]? with
    | some (.scalar (.param j)) => some (.byteLen j)
    | _ => none
  | .field id k e => match readNode penv env (.field id k e) with
    | some (.val s) => some s
    | _ => none
  | _ => none

def readEs (penv : List Ent) (env : List Ent) (es : List AExpr) : Option (List SExpr) :=
  es.mapM (readE penv env)

mutual
/-- Read a record literal whose fields may be record literals or record locals. -/
def readN (penv : List Ent) (env : List Ent) : AExpr → Option NRec
  | .record id es => return .node id (← readNs penv env es)
  | e => (readNode penv env e).or ((readE penv env e).map .val)
def readNs (penv : List Ent) (env : List Ent) : List AExpr → Option NRecs
  | [] => some .nil
  | e :: es => return .cons (← readN penv env e) (← readNs penv env es)
end

/-- A nested-record reading as a value. -/
def nEnt : NRec → Ent
  | .val s => .scalar s
  | r => .nested r

/-- Read a value: a record literal, a parameter or local (scalar or record), a
record field, or a scalar. -/
def readR (penv : List Ent) (env : List Ent) (e : AExpr) : Option Ent :=
  match e with
  | .record id es => match readEs penv env es with
    | some ss => some (.record id ss)
    | none => (readN penv env e).map .nested
  | .local i => env[i]?
  | .param i => penv[i]?
  | .field id k b => (readNode penv env (.field id k b)).map nEnt
  | .none _ => some .none_
  | .some a => return .some_ (← readE penv env a)
  | .resultOk _ a => return .ok_ (← readE penv env a)
  | .resultErr _ a => return .err_ (← readE penv env a)
  | _ => (readE penv env e).map Ent.scalar

/-- A JavaScript expression and an Aeneas value it stands for. -/
def Den (ctx : Ctx) (JL : List Value) (s : SExpr) (v : AValue) : Prop :=
  ∃ w, evalE ctx JL s = some w ∧ Enc ctx v w

mutual
def NRel (ctx : Ctx) (JL : List Value) : NRec → AValue → Prop
  | .val s, v => Den ctx JL s v
  | .node id fs, v => ∃ vs, v = .record id vs ∧ NsRel ctx JL fs vs
def NsRel (ctx : Ctx) (JL : List Value) : NRecs → List AValue → Prop
  | .nil, vs => vs = []
  | .cons x rest, vs => ∃ v vs', vs = v :: vs' ∧ NRel ctx JL x v ∧ NsRel ctx JL rest vs'
end

def EntRel (ctx : Ctx) (JL : List Value) : Ent → AValue → Prop
  | .scalar s, v => Den ctx JL s v
  | .record id fs, v => ∃ vs, v = .record id vs ∧ List.Forall₂ (Den ctx JL) fs vs
  | .none_, v => v = .optNone
  | .some_ s, v => ∃ x, v = .optSome x ∧ Den ctx JL s x
  | .nested r, v => NRel ctx JL r v
  | .ok_ s, v => ∃ x, v = .resOk x ∧ Den ctx JL s x
  | .err_ s, v => ∃ x, v = .resErr x ∧ Den ctx JL s x

def ParamsRel (ctx : Ctx) (JL : List Value) (penv : List Ent) (P : List AValue) : Prop :=
  ∀ (i : Nat) v e, P[i]? = some v → penv[i]? = some e → EntRel ctx JL e v

/-- Read call arguments as values (scalars or records). -/
def readRs (penv : List Ent) (env : List Ent) (es : List AExpr) : Option (List Ent) :=
  es.mapM (readR penv env)

def LocalsRel (ctx : Ctx) (JL : List Value) (env : List Ent) (L : List AValue) : Prop :=
  env.length = L.length ∧ ∀ (i : Nat) v e, L[i]? = some v → env[i]? = some e → EntRel ctx JL e v

section
variable (ctx : Ctx) (P : List AValue) (JL : List Value) (penv : List Ent) (env : List Ent) (L : List AValue)

theorem leafNs_rel (ss : List SExpr) (vs : List AValue) (h : List.Forall₂ (Den ctx JL) ss vs) :
    NsRel ctx JL (leafNs ss) vs := by
  induction h with
  | nil => rfl
  | cons hd _ ih => exact ⟨_, _, rfl, hd, ih⟩

theorem nthN_rel : ∀ (fs : NRecs) (vs : List AValue) (k : Nat) (r : NRec) (v : AValue),
    NsRel ctx JL fs vs → nthN fs k = some r → vs[k]? = some v → NRel ctx JL r v
  | .nil, _, _, _, _, _, h, _ => by simp [nthN] at h
  | .cons x rest, vs, 0, r, v, ⟨v0, vs', hvs, hx, _⟩, h, hv => by
    subst hvs; simp only [nthN, Option.some.injEq] at h; simp at hv; subst h hv; exact hx
  | .cons x rest, vs, k + 1, r, v, ⟨v0, vs', hvs, _, hr⟩, h, hv => by
    subst hvs; simp only [nthN] at h; simp at hv; exact nthN_rel rest vs' k r v hr h hv

theorem entNode_sound {e : Ent} {v : AValue} (h : EntRel ctx JL e v) {r : NRec}
    (hr : entNode (some e) = some r) : NRel ctx JL r v := by
  cases e <;> simp [entNode] at hr
  · obtain ⟨vs, rfl, hf⟩ := h; subst hr; exact ⟨vs, rfl, leafNs_rel ctx JL _ vs hf⟩
  · subst hr; exact h

theorem readNode_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AExpr) (r : NRec), readNode penv env e = some r → ∀ v,
      AeneasScalar.evalExpr P L e = some v → NRel ctx JL r v
  | .param i, r, hr, v, hv => by
    simp only [readNode] at hr
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : penv[i]? with
    | none => simp [hpi, entNode] at hr
    | some e => rw [hpi] at hr; exact entNode_sound ctx JL (hP i v e hv hpi) hr
  | .local i, r, hr, v, hv => by
    simp only [readNode] at hr
    simp only [AeneasScalar.evalExpr] at hv
    cases hei : env[i]? with
    | none => simp [hei, entNode] at hr
    | some e => rw [hei] at hr; exact entNode_sound ctx JL (hL.2 i v e hv hei) hr
  | .field id k x, r, hr, v, hv => by
    simp only [readNode] at hr
    cases hx : readNode penv env x with
    | none => simp [hx] at hr
    | some rx =>
      cases rx with
      | val s => simp [hx] at hr
      | node id' fs =>
        simp only [hx] at hr
        by_cases hid : id' = id
        · subst hid
          simp only [↓reduceIte] at hr
          simp only [AeneasScalar.evalExpr] at hv
          cases hvx : AeneasScalar.evalExpr P L x with
          | none => simp [hvx] at hv
          | some vx =>
            obtain ⟨vs, rfl, hfs⟩ := readNode_sound hP hL x _ hx vx hvx
            simp [hvx] at hv
            exact nthN_rel ctx JL fs vs k r v hfs hr hv
        · simp [hid] at hr
  | .unit, _, hr, _, _ | .literal .., _, hr, _, _ | .boolean .., _, hr, _, _
  | .equal .., _, hr, _, _ | .different .., _, hr, _, _ | .less .., _, hr, _, _
  | .greater .., _, hr, _, _ | .not .., _, hr, _, _ | .record .., _, hr, _, _
  | .byteLiteral .., _, hr, _, _ | .cast .., _, hr, _, _ | .lessEqual .., _, hr, _, _
  | .greaterEqual .., _, hr, _, _ | .byteSliceLength .., _, hr, _, _ | .vectorEmpty .., _, hr, _, _
  | .enumLiteral .., _, hr, _, _ | .optionalU32None .., _, hr, _, _ | .optionalU32Some .., _, hr, _, _
  | .vectorLength .., _, hr, _, _ | .enumResultOk .., _, hr, _, _ | .enumResultErr .., _, hr, _, _
  | .strLiteral .., _, hr, _, _ | .optionalRecordNone .., _, hr, _, _ | .optionalRecordSome .., _, hr, _, _
  | .enumTag .., _, hr, _, _ | .none .., _, hr, _, _ | .some .., _, hr, _, _
  | .resultOk .., _, hr, _, _ | .resultErr .., _, hr, _, _ => by simp [readNode] at hr

theorem readE_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (e : AExpr) (s : SExpr), readE penv env e = some s → ∀ v,
      AeneasScalar.evalExpr P L e = some v → Den ctx JL s v
  | .param i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hpi : penv[i]? with
    | none => simp [hpi] at hs
    | some e =>
      cases e <;> simp [hpi] at hs
      subst hs
      exact hP i v _ hv hpi
  | .local i, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases he : env[i]? with
    | none => simp [he] at hs
    | some e =>
      cases e <;> simp [he] at hs
      subst hs
      exact hL.2 i v _ hv he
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
    cases ha : readE penv env a <;> simp [readE, ha] at hs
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
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := less_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_5, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greater a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greater_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_6, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .lessEqual a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := lessEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_7, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .greaterEqual a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, rfl⟩ := greaterEqual_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_8, ewa, ewb, cmp_enc _ ea eb hn hm]; simp
  | .equal a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := equal_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_9, ewa, ewb, equal_enc ea eb hq true]; simp
  | .different a b, s, hs, v, hv => by
    cases ha : readE penv env a <;> cases hb : readE penv env b <;> simp [readE, ha, hb] at hs
    subst hs; rename_i sa sb
    obtain ⟨va, vb, q, hva, hvb, hq, rfl⟩ := different_cases hv
    obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa ha va hva
    obtain ⟨wb, ewb, eb⟩ := readE_sound hP hL b sb hb vb hvb
    refine ⟨_, ?_, rfl⟩
    rw [evalE.eq_10, ewa, ewb, equal_enc ea eb hq false]; simp
  | .cast t a, s, hs, v, hv => by
    cases t <;> try (simp [readE] at hs; done)
    case u8 =>
      simp only [readE, Bind.bind, Option.bind] at hs
      cases hsa : readE penv env a with
      | none => simp [hsa] at hs
      | some sa =>
      simp only [hsa, Pure.pure, Option.some.injEq] at hs; subst hs
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
      cases hva : AeneasScalar.evalExpr P L a with
      | none => simp [hva] at hv
      | some va =>
        obtain ⟨wa, ewa, ea⟩ := readE_sound hP hL a sa hsa va hva
        cases va <;> simp [hva, AeneasScalar.castValue] at hv <;> subst hv <;> simp [Enc] at ea <;> subst ea
        case uint x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          simp [evalE, ewa, u32Max, cast_u8_u32_val]
        case byte x =>
          refine ⟨.num (UScalar.cast .U8 x).val, ?_, rfl⟩
          have hb := x.hBounds; simp at hb
          simp [evalE, ewa, u32Max, cast_u8_u8_val]; omega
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
    simp only [readE] at hs
    cases hpi : penv[i]? with
    | none => simp [hpi] at hs
    | some sp =>
    cases sp <;> simp [hpi] at hs
    rename_i sx
    cases sx <;> simp at hs
    subst hs
    rename_i j
    simp only [AeneasScalar.evalExpr] at hv
    cases hvi : P[i]? with
    | none => simp [hvi] at hv
    | some pv =>
      obtain ⟨w, hw, ew⟩ := hP i pv _ hvi hpi
      cases pv <;> simp [hvi] at hv
      subst hv
      rename_i sl
      obtain ⟨a, rfl, ha, hlen⟩ := ew
      simp only [evalE] at hw
      refine ⟨.num sl.val.length, ?_, ?_⟩
      · simp [evalE, bytesOf, hw, ha, hlen]
      · simp [Enc, Slice.len_val, hlen]
  | .field id k x, s, hs, v, hv => by
    simp only [readE] at hs
    cases hn : readNode penv env (.field id k x) with
    | none => simp [hn] at hs
    | some r =>
      cases r <;> simp [hn] at hs
      subst hs
      exact readNode_sound ctx P JL penv env L hP hL _ _ hn v hv
  | .unit, _, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    exact ⟨.undef, rfl, rfl⟩
  | .record .., _, hs, _, _ => by simp [readE] at hs
  | .vectorEmpty .., _, hs, _, _ => by simp [readE] at hs
  | .enumLiteral id tag, s, hs, v, hv => by
    simp only [readE, Option.some.injEq] at hs; subst hs
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    have : ((tag.val : Nat) : Int) ≤ u32Max := by have := tag.isLt; unfold u32Max; omega
    exact ⟨.num (tag.val : Nat), by simp [evalE, this], by simp [Enc, U32.ofNatCore]⟩
  | .optionalU32None .., _, hs, _, _ => by simp [readE] at hs
  | .optionalU32Some .., _, hs, _, _ => by simp [readE] at hs
  | .vectorLength .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultOk .., _, hs, _, _ => by simp [readE] at hs
  | .enumResultErr .., _, hs, _, _ => by simp [readE] at hs
  | .strLiteral .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordNone .., _, hs, _, _ => by simp [readE] at hs
  | .optionalRecordSome .., _, hs, _, _ => by simp [readE] at hs
  | .enumTag id a, s, hs, v, hv => by
    simp only [readE] at hs
    simp only [AeneasScalar.evalExpr] at hv
    cases hva : AeneasScalar.evalExpr P L a with
    | none => simp [hva] at hv
    | some va =>
      obtain ⟨wa, ewa, enc⟩ := readE_sound hP hL a s hs va hva
      cases va <;> simp [hva, AeneasScalar.evalEnumTag] at hv
      obtain ⟨-, rfl⟩ := hv
      simp [Enc] at enc; subst enc
      exact ⟨_, ewa, by simp [Enc]⟩
  | .none .., _, hs, _, _ => by simp [readE] at hs
  | .some .., _, hs, _, _ => by simp [readE] at hs

theorem readEs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (es : List AExpr) (ss : List SExpr), readEs penv env es = some ss → ∀ vs,
      AeneasScalar.evalArguments P L es = some vs → List.Forall₂ (Den ctx JL) ss vs
  | [], ss, hs, vs, hv => by
    simp [readEs] at hs; simp [AeneasScalar.evalArguments] at hv; subst hs hv; exact .nil
  | e :: es, ss, hs, vs, hv => by
    simp only [readEs, List.mapM_cons, Bind.bind, Option.bind] at hs
    cases he : readE penv env e <;> simp [he] at hs
    cases hes : es.mapM (readE penv env) <;> simp [hes] at hs
    subst hs
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact .cons (readE_sound ctx P JL penv env L hP hL e _ he _ hve)
      (readEs_sound hP hL es _ hes _ hves)

theorem mapM_eval (es : List AExpr) : es.mapM (AeneasScalar.evalExpr P L) = AeneasScalar.evalArguments P L es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.mapM_cons, AeneasScalar.evalArguments, ih]

mutual
theorem readN_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : NRec) (hr : readN penv env e = some r) (v : AValue)
    (hv : AeneasScalar.evalExpr P L e = some v) : NRel ctx JL r v := by
  by_cases hrec : ∃ id es, e = .record id es
  · obtain ⟨id, es, he⟩ := hrec
    rw [he] at hr hv
    simp only [readN, Bind.bind, Option.bind] at hr
    cases hs : readNs penv env es <;> simp [hs, Pure.pure] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind, mapM_eval] at hv
    cases hvs : AeneasScalar.evalArguments P L es <;> simp [hvs, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readNs_sound hP hL es _ hs _ hvs⟩
  · rw [readN.eq_2 _ _ _ (fun id es h => hrec ⟨id, es, h⟩)] at hr
    cases hl : readNode penv env e with
    | some r' =>
      simp only [hl, Option.some_or, Option.some.injEq] at hr; subst hr
      exact readNode_sound ctx P JL penv env L hP hL e _ hl v hv
    | none =>
    simp only [hl, Option.none_or] at hr
    cases hs : readE penv env e <;> simp [hs] at hr
    subst hr
    exact readE_sound ctx P JL penv env L hP hL e _ hs v hv
termination_by sizeOf e
decreasing_by all_goals (subst_vars; simp_wf)

theorem readNs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (es : List AExpr) (rs : NRecs) (hr : readNs penv env es = some rs) (vs : List AValue)
    (hv : AeneasScalar.evalArguments P L es = some vs) : NsRel ctx JL rs vs := by
  match es, hr, hv with
  | [], hr, hv =>
    simp only [readNs, Option.some.injEq] at hr; subst hr
    simp only [AeneasScalar.evalArguments, Option.some.injEq] at hv; subst hv
    rfl
  | e :: es, hr, hv =>
    simp only [readNs, Bind.bind, Option.bind] at hr
    cases h1 : readN penv env e <;> simp [h1] at hr
    cases h2 : readNs penv env es <;> simp [h2, Pure.pure] at hr
    subst hr
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact ⟨_, _, rfl, readN_sound hP hL e _ h1 _ hve, readNs_sound hP hL es _ h2 _ hves⟩
termination_by sizeOf es
end

theorem readR_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : Ent) (hr : readR penv env e = some r) (v : AValue)
    (hv : AeneasScalar.evalExpr P L e = some v) : EntRel ctx JL r v := by
  unfold readR at hr
  split at hr
  · rename_i id es
    cases hs : readEs penv env es with
    | some ss =>
      simp only [hs, Option.some.injEq] at hr
      subst hr
      simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind, mapM_eval] at hv
      cases hvs : AeneasScalar.evalArguments P L es <;> simp [hvs, Pure.pure] at hv
      subst hv
      exact ⟨_, rfl, readEs_sound ctx P JL penv env L hP hL es _ hs _ hvs⟩
    | none =>
      simp only [hs] at hr
      cases hn : readN penv env (.record id es) <;> simp [hn] at hr
      subst hr
      exact readN_sound ctx P JL penv env L hP hL _ _ hn v hv
  · rename_i i
    simp only [AeneasScalar.evalExpr] at hv
    exact hL.2 i v r hv hr
  · rename_i i
    simp only [AeneasScalar.evalExpr] at hv
    exact hP i v r hv hr
  · rename_i id k b
    cases hn : readNode penv env (.field id k b) with
    | none => simp [hn] at hr
    | some n =>
      simp only [hn, Option.map_some, Option.some.injEq] at hr
      subst hr
      have := readNode_sound ctx P JL penv env L hP hL _ _ hn v hv
      cases n <;> exact this
  · simp only [Option.some.injEq] at hr; subst hr
    simp only [AeneasScalar.evalExpr, Option.some.injEq] at hv; subst hv
    rfl
  · rename_i a
    cases hs : readE penv env a <;> simp [hs] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
    cases hva : AeneasScalar.evalExpr P L a <;> simp [hva, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readE_sound ctx P JL penv env L hP hL a _ hs _ hva⟩
  all_goals try (
    rename_i a
    cases hs : readE penv env a <;> simp [hs] at hr
    subst hr
    simp only [AeneasScalar.evalExpr, Bind.bind, Option.bind] at hv
    cases hva : AeneasScalar.evalExpr P L a <;> simp [hva, Pure.pure] at hv
    subst hv
    exact ⟨_, rfl, readE_sound ctx P JL penv env L hP hL a _ hs _ hva⟩)
  · cases hs : readE penv env e <;> simp [hs] at hr
    subst hr
    exact readE_sound ctx P JL penv env L hP hL e _ hs v hv


theorem readRs_sound (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    ∀ (es : List AExpr) (rs : List Ent), readRs penv env es = some rs → ∀ vs,
      AeneasScalar.evalArguments P L es = some vs → List.Forall₂ (EntRel ctx JL) rs vs
  | [], rs, hs, vs, hv => by
    simp [readRs] at hs; simp [AeneasScalar.evalArguments] at hv; subst hs hv; exact .nil
  | e :: es, rs, hs, vs, hv => by
    simp only [readRs, List.mapM_cons, Bind.bind, Option.bind] at hs
    cases he : readR penv env e <;> simp [he] at hs
    cases hes : es.mapM (readR penv env) <;> simp [hes] at hs
    subst hs
    simp only [AeneasScalar.evalArguments, Bind.bind, Option.bind] at hv
    cases hve : AeneasScalar.evalExpr P L e <;> simp [hve] at hv
    cases hves : AeneasScalar.evalArguments P L es <;> simp [hves, Pure.pure] at hv
    subst hv
    exact .cons (readR_sound ctx P JL penv env L hP hL e _ he _ hve)
      (readRs_sound hP hL es _ hes _ hves)
end

/-! ## Locals that survive new JavaScript locals, and locals below a bound -/

/-- Every JavaScript local the expression reads is below `b`. -/
def below (b : Nat) : SExpr → Bool
  | .param _ => true
  | .local i => decide (i < b)
  | .lit _ => true
  | .boolean _ => true
  | .less x y | .greater x y | .lessEq x y | .greaterEq x y | .equal x y | .different x y | .plus x y
  | .rem x y =>
    below b x && below b y
  | .not x => below b x
  | .byteLen _ => true
  | .byteAt _ x => below b x
  | .null | .undef | .str _ => true

def Ent.below (b : Nat) : Ent → Bool
  | .scalar s => AeneasJsCoreCheck.below b s
  | .record _ fs => fs.all (AeneasJsCoreCheck.below b)
  | .none_ => true
  | .some_ s => AeneasJsCoreCheck.below b s
  -- Nested records are only returned, never carried out of a loop.
  | .nested _ => false
  | .ok_ s | .err_ s => AeneasJsCoreCheck.below b s

theorem evalE_prefix (ctx : Ctx) (X Y : List Value) :
    ∀ s, below X.length s = true → evalE ctx (X ++ Y) s = evalE ctx X s := by
  intro s
  induction s with
  | param i => intro _; rfl
  | «local» i =>
    intro h
    simp only [below, decide_eq_true_eq] at h
    simp only [evalE, List.getElem?_append_left h]
  | lit n => intro _; rfl
  | boolean b => intro _; rfl
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb
  | equal a b iha ihb | different a b iha ihb | plus a b iha ihb | rem a b iha ihb =>
    intro h
    simp only [below, Bool.and_eq_true] at h
    simp only [evalE, iha h.1, ihb h.2]
  | not a iha => intro h; simp only [below] at h; simp only [evalE, iha h]
  | byteLen i => intro _; rfl
  | null => intro _; rfl
  | undef => intro _; rfl
  | str _ => intro _; rfl
  | byteAt i e ih => intro h; simp only [below] at h; simp only [evalE, ih h]

section
variable {ctx : Ctx} {JL : List Value}

theorem den_append {s : SExpr} {v : AValue} (X : List Value) (h : Den ctx JL s v) : Den ctx (JL ++ X) s v := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, AeneasJsCoreRead.evalE_append ctx JL X s w hw, e⟩

theorem den_prefix {s : SExpr} {v : AValue} (X : List Value) (hb : below JL.length s = true)
    (h : Den ctx (JL ++ X) s v) : Den ctx JL s v := by
  obtain ⟨w, hw, e⟩ := h
  exact ⟨w, by rw [← evalE_prefix ctx JL X s hb]; exact hw, e⟩

mutual
theorem nRel_append {r : NRec} {v : AValue} (X : List Value) (h : NRel ctx JL r v) :
    NRel ctx (JL ++ X) r v := by
  match r, h with
  | .val s, h => exact den_append X h
  | .node id fs, ⟨vs, hv, hf⟩ => exact ⟨vs, hv, nsRel_append X hf⟩
theorem nsRel_append {r : NRecs} {vs : List AValue} (X : List Value) (h : NsRel ctx JL r vs) :
    NsRel ctx (JL ++ X) r vs := by
  match r, h with
  | .nil, h => exact h
  | .cons x rest, ⟨v, vs', hv, hx, hr⟩ => exact ⟨v, vs', hv, nRel_append X hx, nsRel_append X hr⟩
end

theorem entRel_append {r : Ent} {v : AValue} (X : List Value) (h : EntRel ctx JL r v) :
    EntRel ctx (JL ++ X) r v := by
  cases r with
  | scalar s => exact den_append X h
  | record id fs =>
    obtain ⟨vs, rfl, hf⟩ := h
    exact ⟨vs, rfl, hf.imp fun _ _ => den_append X⟩
  | none_ => exact h
  | some_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_append X hx⟩
  | nested r => exact nRel_append X h
  | ok_ s | err_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_append X hx⟩

theorem entRel_prefix {r : Ent} {v : AValue} (X : List Value) (hb : r.below JL.length = true)
    (h : EntRel ctx (JL ++ X) r v) : EntRel ctx JL r v := by
  cases r with
  | scalar s => exact den_prefix X hb h
  | record id fs =>
    obtain ⟨vs, rfl, hf⟩ := h
    simp only [Ent.below, List.all_eq_true] at hb
    refine ⟨vs, rfl, ?_⟩
    induction hf with
    | nil => exact .nil
    | cons h _ ih =>
      exact .cons (den_prefix X (hb _ (by simp)) h) (ih fun x hx => hb x (by simp [hx]))
  | none_ => exact h
  | some_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_prefix X hb hx⟩
  | nested r => simp [Ent.below] at hb
  | ok_ s | err_ s =>
    obtain ⟨x, rfl, hx⟩ := h
    exact ⟨x, rfl, den_prefix X hb hx⟩

theorem paramsRel_append {penv : List Ent} {P : List AValue} (X : List Value)
    (h : ParamsRel ctx JL penv P) : ParamsRel ctx (JL ++ X) penv P :=
  fun i v s hv hs => entRel_append X (h i v s hv hs)

theorem localsRel_append {env : List Ent} {L : List AValue} (X : List Value)
    (h : LocalsRel ctx JL env L) : LocalsRel ctx (JL ++ X) env L :=
  ⟨h.1, fun i v e hv he => entRel_append X (h.2 i v e hv he)⟩

theorem localsRel_push {env : List Ent} {L : List AValue} (h : LocalsRel ctx JL env L)
    {r : Ent} {v : AValue} (hr : EntRel ctx JL r v) : LocalsRel ctx JL (env ++ [r]) (L ++ [v]) := by
  refine ⟨by simp [h.1], fun i u t hu ht => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hu
    rw [List.getElem?_append_left (by rw [h.1]; exact hi)] at ht
    exact h.2 i u t hu ht
  · have hi' : i = L.length := by
      have := (List.getElem?_eq_some_iff.mp hu).1; simp at this; omega
    subst hi'
    simp at hu
    rw [← h.1] at ht; simp at ht
    subst hu ht
    exact hr

end

/-! ## The checker -/

/-- What the checker needs from the unit. -/
structure Tab where
  /-- The field names of record `id`, in order. -/
  names : Nat → Option (List Name)
  /-- Callees that may be inlined (their bodies must be loops). -/
  fns : String → Option AeneasScalar.Tree
  /-- Allow an unchecked JavaScript `+` for a checked Aeneas `u32` addition. -/
  lax : Bool
  /-- For a record that stands for a payload enum (field 0 the variant's tag):
  each variant's name and its JavaScript fields with the record slot each reads. -/
  views : Nat → Option (List (Name × List (Name × Nat))) := fun _ => none

/-- The JavaScript locals `base, …, base + k - 1`. -/
def stateVars (base k : Nat) : List SExpr := (List.range k).map fun i => .local (base + i)

def stateEnv (base k : Nat) : List Ent := (stateVars base k).map Ent.scalar

/-- A read expression matches a JavaScript one up to `SExpr.canon` (comparisons
facing one way), which keeps the value. -/
def eqc (o : Option SExpr) (s : SExpr) : Bool := o.map SExpr.canon == some s.canon

def eqcs (o : Option (List SExpr)) (ss : List SExpr) : Bool :=
  o.map (·.map SExpr.canon) == some (ss.map SExpr.canon)

theorem eqc_spec {o : Option SExpr} {s : SExpr} (h : eqc o s = true) :
    ∃ s0, o = some s0 ∧ ∀ ps lv, evalE ps lv s0 = evalE ps lv s := by
  cases o with
  | none => simp [eqc] at h
  | some s0 =>
    simp only [eqc, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    exact ⟨s0, rfl, fun ps lv => by rw [← canon_eval ps lv s0, h, canon_eval]⟩

/-- Expressions with the same value everywhere. -/
def SameE (a b : SExpr) : Prop := ∀ ps lv, evalE ps lv a = evalE ps lv b

theorem sameE_of_canon : ∀ {xs ys : List SExpr}, xs.map SExpr.canon = ys.map SExpr.canon →
    List.Forall₂ SameE xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons (fun ps lv => by rw [← canon_eval ps lv x, h.1, canon_eval]) (sameE_of_canon h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem eqcs_spec {o : Option (List SExpr)} {ss : List SExpr} (h : eqcs o ss = true) :
    ∃ ss0, o = some ss0 ∧ List.Forall₂ SameE ss0 ss := by
  cases o with
  | none => simp [eqcs] at h
  | some ss0 =>
    simp only [eqcs, Option.map_some, beq_iff_eq, Option.some.injEq] at h
    exact ⟨ss0, rfl, sameE_of_canon h⟩

theorem den_same {ctx : Ctx} {JL : List Value} {a b : SExpr} {v : AValue} (h : SameE a b) (d : Den ctx JL a v) :
    Den ctx JL b v := by
  obtain ⟨w, hw, e⟩ := d; exact ⟨w, by rw [← h]; exact hw, e⟩

theorem forall2_same {ctx : Ctx} {JL : List Value} :
    ∀ {xs ys : List SExpr} {vs : List AValue}, List.Forall₂ SameE xs ys → List.Forall₂ (Den ctx JL) xs vs →
      List.Forall₂ (Den ctx JL) ys vs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h t, .cons d u => .cons (den_same h d) (forall2_same t u)

theorem readE_sound_c {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {e : AExpr} {s : SExpr} (h : eqc (readE penv env e) s = true) {v : AValue}
    (hv : AeneasScalar.evalExpr P L e = some v) : Den ctx JL s v := by
  obtain ⟨s0, h0, hs⟩ := eqc_spec h
  exact den_same hs (readE_sound ctx P JL penv env L hP hL e s0 h0 v hv)

theorem readEs_sound_c {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {es : List AExpr} {ss : List SExpr} (h : eqcs (readEs penv env es) ss = true) {vs : List AValue}
    (hv : AeneasScalar.evalArguments P L es = some vs) : List.Forall₂ (Den ctx JL) ss vs := by
  obtain ⟨s0, h0, hs⟩ := eqcs_spec h
  have F := readEs_sound ctx P JL penv env L hP hL es s0 h0 vs hv
  have : ∀ {xs ys : List SExpr} {vs : List AValue}, List.Forall₂ SameE xs ys →
      List.Forall₂ (Den ctx JL) xs vs → List.Forall₂ (Den ctx JL) ys vs := forall2_same
  exact this hs F

theorem eqcs_length {o : Option (List SExpr)} {ss : List SExpr} (h : eqcs o ss = true) :
    ∃ ss0, o = some ss0 ∧ ss0.length = ss.length := by
  obtain ⟨s0, h0, hs⟩ := eqcs_spec h; exact ⟨s0, h0, hs.length_eq⟩

/-- A condition is checked by the expression it tests. -/
def chkC (penv : List Ent) (env : List Ent) (c : AeneasScalar.Condition) (c' : Cond) : Bool :=
  eqc (readE penv env (AeneasJsCoreSound.condExpr c)) c'.expr

def rfKeys : RFields → List Name
  | .nil => []
  | .cons k _ rest => k :: rfKeys rest

def rvKeys : RVals → List Name
  | .nil => []
  | .cons k _ rest => k :: rvKeys rest

mutual
/-- A nested record against a JavaScript object of objects with the table's field names. -/
def nOk (tab : Tab) : NRec → RExpr → Bool
  | .val s, .val s' => s.canon == s'.canon
  | .node id fs, .obj rf => tab.names id == some (rfKeys rf) && nsOk tab fs rf
  | _, _ => false
def nsOk (tab : Tab) : NRecs → RFields → Bool
  | .nil, .nil => true
  | .cons x xs, .cons _ e rest => nOk tab x e && nsOk tab xs rest
  | _, _ => false
end

/-- The record slots a payload variant shows, in its JavaScript order. -/
def pick {α : Type} (xs : List α) : List (Name × Nat) → Option (List α)
  | [] => some []
  | q :: fl => match xs[q.2]?, pick xs fl with
    | some a, some rest => some (a :: rest)
    | _, _ => none

/-- A payload enum's record returned as `{ $tag: "Variant", field: slot, … }`:
the tag is a literal `k` on this path and the object shows variant `k`. -/
def payOk (tab : Tab) (id : Nat) (ss : List SExpr) : List (Name × SExpr) → Bool
  | (key, .str nm') :: rest =>
    match tab.views id, ss.head?.map SExpr.canon with
    | some vw, some (.lit k) => match vw[k]? with
      | some (nm, fl) => match pick ss fl with
        | some sl => key == "$tag" && nm' == nm && rest.map Prod.fst == fl.map Prod.fst &&
            (rest.map Prod.snd).map SExpr.canon == sl.map SExpr.canon
        | none => false
      | none => false
    | _, _ => false
  | _ => false

/-- A returned value: a scalar, or a record as a fresh object with the table's field names. -/
def retOk (tab : Tab) : Ent → Tree → Bool
  | .scalar s, .ret s' => s.canon == s'.canon
  | .record id ss, .record fs =>
    (tab.names id == some (fs.map Prod.fst) && ss.map SExpr.canon == (fs.map Prod.snd).map SExpr.canon) ||
      payOk tab id ss fs
  | .none_, .ret s' => s'.canon == .null
  | .some_ s, .record [(k, s')] => k == "value" && s.canon == s'.canon
  | .nested r, .obj fs => nOk tab r (.obj fs)
  | _, _ => false

def chkRet (tab : Tab) (penv : List Ent) (env : List Ent) (e : AExpr) (j : Tree) : Bool :=
  match readR penv env e with
  | some r => retOk tab r j
  | none => false

/-- The value a loop's first `done` reads, with JavaScript locals counted from `m`. -/
def doneOf (penv : List Ent) : List Ent → Nat → AeneasScalar.LoopStep → Option Ent
  | env, _, .done e => readR penv env e
  | env, m, .branch _ y n => match doneOf penv env m y with
    | some r => some r
    | none => doneOf penv env m n
  | env, m, .bind _ (.ret e) b => match readR penv env e with
    | some r => doneOf penv (env ++ [r]) m b
    | none => none
  | env, m, .bind _ _ b => doneOf penv (env ++ [.scalar (.local m)]) (m + 1) b
  | _, _, _ => none

/-- A loop's initial state and done value, if its head matches: JavaScript locals
`n, …, n + k - 1` hold the state, and the done value reads only the locals before
the loop and the state. -/
def loopHead (penv : List Ent) (env : List Ent) (n : Nat) (init : List AExpr) (body : AeneasScalar.LoopStep)
    (init' : List SExpr) : Option Ent :=
  if eqcs (readEs penv env init) init' then
    match doneOf penv (env ++ stateEnv n init.length) (n + init.length) body with
    | some r => if r.below (n + init.length) then some r else none
    | none => none
  else none

/-- Checks an inlined callee loop: given the callee's parameters as caller
expressions, the JavaScript locals in scope and the JavaScript loop head, the
done value and the state size. -/
abbrev Callee := List Ent → Nat → String → List SExpr → Tree → Option (Ent × Nat)

/-- What the `yes` branch of a comparison tells: the smaller side is below the
larger, so below `u32::MAX`. -/
def newFacts (penv : List Ent) (env : List Ent) : AeneasScalar.Condition → List SExpr
  | .less a _ => (readE penv env a).toList
  | .greater _ b => (readE penv env b).toList
  | .atom _ => []

/-- A checked `a + 1` cannot overflow when `a` is known to be below `u32::MAX`. -/
def plusOk (fs : List SExpr) (penv : List Ent) (env : List Ent) (a b : AExpr) : Bool :=
  readE penv env b == some (.lit 1) &&
    match readE penv env a with
    | some s => fs.contains s
    | none => false

/-- JavaScript branches that cannot be taken: `if (true)`, and an index guard
`s >= u32::MAX` that throws, where `s` is known to be below `u32::MAX`. The
checker drops them before comparing a JavaScript subtree. -/
def skipJ (fs : List SExpr) : Tree → Tree
  | .branch (.atom (.boolean true)) y _ => skipJ fs y
  | .branch (.atom (.greaterEq s (.lit m))) .panic n' =>
    if m == u32Max.toNat && fs.contains s then skipJ fs n'
    else .branch (.atom (.greaterEq s (.lit m))) .panic n'
  | j => j

/-- Inlines a non-loop callee: `inl penv' fs n f j K` checks callee `f` (its
parameters read as `penv'`) against `j`, continuing with `K` from its locals. -/
abbrev Inliner := List Ent → List SExpr → Nat → String → Tree → (List Ent → Nat → Tree → Bool) → Bool

/-- A condition whose value is known on this path (a payload enum's tag tested
against a literal after its constructor was inlined). -/
def litC (penv : List Ent) (env : List Ent) (c : AeneasScalar.Condition) : Option Bool :=
  (readE penv env (AeneasJsCoreSound.condExpr c)).bind litBool

mutual
/-- A callee inlined by the emitter: one checked step or a return, a branch
between such trees, or a call (to a loop callee or, through `inl`, to another
inlined callee) followed by such a tree. The same checks as `chkB` for `ret`,
`add` and `sub`. -/
def chkLeafB (tab : Tab) (cal : Callee) (inl : Inliner) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat) :
    AeneasScalar.Tree → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | .ret e, j, K => match readR penv env e with
    | some r => K (env ++ [r]) n j
    | none => false
  | .add a b, .bind .add sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .add a b, .let_ (.plus sa sb) j, K =>
    (tab.lax || plusOk fs penv env a b) && eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  -- A tail `return a + b` is `let x = a + b; return x`.
  | .add a b, .arith .add sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  -- A callee that branches: the emitter inlines it, so the caller's rest runs in each arm.
  | .branch c y no, .branch c' y' n', K =>
    (chkC penv env c c' && chkLeafB tab cal inl penv fs env n y y' K && chkLeafB tab cal inl penv fs env n no n' K) ||
    (match litC penv env c with
      | some true => chkLeafB tab cal inl penv fs env n y (.branch c' y' n') K
      | some false => chkLeafB tab cal inl penv fs env n no (.branch c' y' n') K
      | none => false)
  -- A condition known on this path: the JavaScript already took its arm.
  | .branch c y no, j, K => match litC penv env c with
    | some true => chkLeafB tab cal inl penv fs env n y j K
    | some false => chkLeafB tab cal inl penv fs env n no j K
    | none => false
  -- A panic or a failed `assert!` is a JavaScript throw.
  | .panic, .panic, _ => true
  | .assertFail, .panic, _ => true
  -- A callee that first names a value (`let x = e as u32;`), then goes on.
  | .bind _ (.ret e) b, j, K => match readR penv env e with
    | some r => chkLeafB tab cal inl penv fs (env ++ [r]) n b j K
    | none => false
  -- A callee that first calls another callee (a loop, or one inlined in turn),
  -- then goes on from that call's value.
  | .bind _ (.call f args) b, j, K => match readRs penv env args with
    | some penv' =>
      (match j with
        | .loop init' body' after => match cal penv' n f init' body' with
          | some (r, k) => chkLeafB tab cal inl penv [] (env ++ [r]) (n + k) b after K
          | none => false
        | _ => false) ||
      inl penv' fs n f j (fun env' n' j' => match env'.getLast? with
        | some r => chkLeafB tab cal inl penv [] (env ++ [r]) n' b j' K
        | none => false)
    | none => false
  -- A match on a field-less enum: a chain of `===` tests, or the arm the
  -- JavaScript already took when the subject is known on this path.
  | .matchEnum _ subj arms, j, K => match readE penv env subj with
    | some s => chkLeafArms tab cal inl penv fs env n s arms j K
    | none => false
  | _, _, _ => false

/-- `chkArms` for an inlined callee: each arm goes on as the caller's rest `K`. -/
def chkLeafArms (tab : Tab) (cal : Callee) (inl : Inliner) (penv : List Ent) (fs : List SExpr) (env : List Ent)
    (n : Nat) (s : SExpr) : List (Nat × AeneasScalar.Tree) → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | [(_, a)], j, K => chkLeafB tab cal inl penv fs env n a j K
  | (t, a) :: rest, j, K =>
    (match j with
      | .branch c y no => decide ((t : Int) ≤ u32Max) && eqc (some (.equal s (.lit t))) c.expr &&
          chkLeafB tab cal inl penv fs env n a y K && chkLeafArms tab cal inl penv fs env n s rest no K
      | _ => false) ||
    (match litBool (.equal s (.lit t)) with
      | some true => chkLeafB tab cal inl penv fs env n a j K
      | some false => chkLeafArms tab cal inl penv fs env n s rest j K
      | none => false)
  | _, _, _ => false
end

/-- Non-loop callees inlined inside an inlined callee, at most `d` calls deep. -/
def leafAt (tab : Tab) (cal : Callee) : Nat → Inliner
  | 0 => fun _ _ _ _ _ _ => false
  | d + 1 => fun penv' fs n f j K => match tab.fns f with
    | some t => chkLeafB tab cal (leafAt tab cal d) penv' fs [] n t j K
    | none => false

/-- The caller's continuation after an inlined callee: the callee's last local is the call's value. -/
def afterCall (env : List Ent) (K : List Ent → Nat → Tree → Bool) : List Ent → Nat → Tree → Bool :=
  fun env' n' j' => match env'.getLast? with
    | some r => K (env ++ [r]) n' j'
    | none => false

mutual
/-- `t` (with Aeneas locals `env`, `n` JavaScript locals and the expressions `fs`
known to be below `u32::MAX`) computes as `j`. -/
def chkT (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) :
    List Ent → Nat → AeneasScalar.Tree → Tree → Bool
  | env, _, .ret e, j => chkRet tab penv env e j
  | env, _, .add a b, .arith .add sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, _, .sub a b, .arith .sub sa sb => eqc (readE penv env a) sa && eqc (readE penv env b) sb
  | env, n, .branch c y no, .branch c' y' n' =>
    (chkC penv env c c' && chkT tab cal penv (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') &&
      chkT tab cal penv fs env n no (skipJ fs n')) ||
    -- `if (!e) A else B` checks as `if (e) B else A`.
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkT tab cal penv (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') &&
          chkT tab cal penv fs env n no (skipJ fs y')
      | _ => false) ||
    -- The JavaScript already took the arm a known condition selects.
    (match litC penv env c with
      | some true => chkT tab cal penv fs env n y (.branch c' y' n')
      | some false => chkT tab cal penv fs env n no (.branch c' y' n')
      | none => false)
  | env, n, .branch c y no, j => match litC penv env c with
    | some true => chkT tab cal penv fs env n y j
    | some false => chkT tab cal penv fs env n no j
    | none => false
  | env, n, .bind _ v k, j =>
    chkB tab cal penv fs env n v j (fun env' n' j' => chkT tab cal penv fs env' n' k (skipJ fs j'))
  | _, _, .panic, .panic => true
  -- A failed `assert!` is a JavaScript throw too.
  | _, _, .assertFail, .panic => true
  | env, n, .loop _ _ init body, .loop init' body' after =>
    match loopHead penv env n init body init' with
    | some r =>
      chkS tab cal penv n init.length r [] (env ++ stateEnv n init.length) (n + init.length) body (skipJ [] body') &&
        retOk tab r after
    | none => false
  -- A match on an option whose case is known on this path (the JavaScript
  -- `null` test was decided when the callee was inlined).
  | env, n, .matchOption (.local i) no yes, j => match env[i]? with
    | some .none_ => chkT tab cal penv fs env n no j
    | some (.some_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n yes j
    | _ => false
  -- A match on a result whose arm is known on this path (the JavaScript
  -- `r[0]` test was decided when the callee was inlined).
  | env, n, .matchResult (.local i) ok err, j => match env[i]? with
    | some (.ok_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n ok j
    | some (.err_ s) => chkT tab cal penv fs (env ++ [.scalar s]) n err j
    | _ => false
  -- A function that returns a call checks as `let x = call; return x`.
  | env, n, .call f args, j =>
    chkB tab cal penv fs env n (.call f args) j (fun env' _ j' => chkRet tab penv env' (.local env.length) j')
  -- A match on a field-less enum (its discriminant) is a chain of `===` tests.
  | env, n, .matchEnum _ subj arms, j => match readE penv env subj with
    | some s => chkArms tab cal penv fs env n s arms j
    | none => false
  | _, _, _, _ => false

/-- Enum match arms against `if (s === t0) A0 else if ... else An`: the last arm
needs no test. -/
def chkArms (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat)
    (s : SExpr) : List (Nat × AeneasScalar.Tree) → Tree → Bool
  | [(_, a)], j => chkT tab cal penv fs env n a j
  | (t, a) :: rest, j =>
    (match j with
      | .branch c y no => decide ((t : Int) ≤ u32Max) && eqc (some (.equal s (.lit t))) c.expr &&
          chkT tab cal penv fs env n a (skipJ fs y) && chkArms tab cal penv fs env n s rest (skipJ fs no)
      | _ => false) ||
    -- The subject is known on this path: the JavaScript already took its arm.
    (match litBool (.equal s (.lit t)) with
      | some true => chkT tab cal penv fs env n a j
      | some false => chkArms tab cal penv fs env n s rest j
      | none => false)
  | _, _ => false

/-- A loop step: `next` for `continue`, and for `done` an `exit` with the state unchanged. -/
def chkS (tab : Tab) (cal : Callee) (penv : List Ent) (base k : Nat) (r : Ent) (fs : List SExpr) :
    List Ent → Nat → AeneasScalar.LoopStep → Tree → Bool
  | env, _, .cont es, .next ss => eqcs (readEs penv env es) ss && es.length == k
  | env, _, .done e, .exit ss => readR penv env e == some r && ss == stateVars base k
  | env, n, .branch c y no, .branch c' y' n' =>
    (chkC penv env c c' && chkS tab cal penv base k r (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') &&
      chkS tab cal penv base k r fs env n no (skipJ fs n')) ||
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkS tab cal penv base k r (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') &&
          chkS tab cal penv base k r fs env n no (skipJ fs y')
      | _ => false)
  | env, n, .bind _ v b, j =>
    chkB tab cal penv fs env n v j (fun env' n' j' => chkS tab cal penv base k r fs env' n' b (skipJ fs j'))
  | _, _, .panic, .panic => true
  | _, _, .assertFail, .panic => true
  | _, _, _, _ => false

/-- A value bound to the next Aeneas local, then the rest (`K`). -/
def chkB (tab : Tab) (cal : Callee) (penv : List Ent) (fs : List SExpr) (env : List Ent) (n : Nat) :
    AeneasScalar.Tree → Tree → (List Ent → Nat → Tree → Bool) → Bool
  | .ret e, j, K => match readR penv env e with
    | some r => K (env ++ [r]) n j
    | none => false
  | .add a b, .bind .add sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .add a b, .let_ (.plus sa sb) j, K =>
    (tab.lax || plusOk fs penv env a b) && eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) j
  | .sub a b, .bind .sub sa sb j, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb && K (env ++ [.scalar (.local n)]) (n + 1) j
  -- A tail `return a + b` is `let x = a + b; return x`.
  | .add a b, .arith .add sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .sub a b, .arith .sub sa sb, K =>
    eqc (readE penv env a) sa && eqc (readE penv env b) sb &&
      K (env ++ [.scalar (.local n)]) (n + 1) (.ret (.local n))
  | .panic, .panic, _ => true
  | .assertFail, .panic, _ => true
  | .byteSliceGet (.param p) i, .let_ (.byteAt q si) j, K =>
    penv[p]? == some (.scalar (.param q)) && eqc (readE penv env i) si && K (env ++ [.scalar (.local n)]) (n + 1) j
  | .loop _ _ init body, .loop init' body' after, K =>
    match loopHead penv env n init body init' with
    | some r =>
      chkS tab cal penv n init.length r [] (env ++ stateEnv n init.length) (n + init.length) body (skipJ [] body') &&
        K (env ++ [r]) (n + init.length) after
    | none => false
  -- A value chosen by a branch: the JavaScript runs the rest in each arm.
  | .branch c y no, .branch c' y' n', K =>
    (chkC penv env c c' && chkB tab cal penv (newFacts penv env c ++ fs) env n y
        (skipJ (newFacts penv env c ++ fs) y') K &&
      chkB tab cal penv fs env n no (skipJ fs n') K) ||
    (match c' with
      | .atom (.not e) => chkC penv env c (.atom e) &&
          chkB tab cal penv (newFacts penv env c ++ fs) env n y (skipJ (newFacts penv env c ++ fs) n') K &&
          chkB tab cal penv fs env n no (skipJ fs y') K
      | _ => false)
  | .call f args, j, K =>
    (match j with
      | .loop init' body' after => match readRs penv env args with
        | some penv' => match cal penv' n f init' body' with
          | some (r, k) => K (env ++ [r]) (n + k) after
          | none => false
        | none => false
      | _ => false) ||
    (match tab.fns f, readRs penv env args with
      | some t, some penv' => chkLeafB tab cal (leafAt tab cal 2) penv' fs [] n t j (afterCall env K)
      | _, _ => false)
  | _, _, _ => false
end

/-- Inlined callees, at most `d` calls deep. -/
def calleeAt (tab : Tab) : Nat → Callee
  | 0 => fun _ _ _ _ _ => none
  | d + 1 => fun penv' n f init' body' => match tab.fns f with
    | some (.loop _ _ init body) => match loopHead penv' [] n init body init' with
      | some r =>
        if chkS tab (calleeAt tab d) penv' n init.length r [] ([] ++ stateEnv n init.length) (n + init.length) body
            (skipJ [] body')
        then some (r, init.length) else none
      | none => none
    | _ => none

/-! ## What a check means -/

/-- From some fuel on. -/
def Ev (P : Nat → Prop) : Prop := ∃ f0, ∀ f, f0 ≤ f → P f

/-- From some fuel and loop count on. -/
def Ev2 (P : Nat → Nat → Prop) : Prop := ∃ f0, ∀ f c, f0 ≤ f → f0 ≤ c → P f c

/-- The Aeneas failures that must be JavaScript panics. -/
def Claim (lax : Bool) (e : Error) : Prop :=
  e ≠ .undef ∧ e ≠ .arrayOutOfBounds ∧ (lax = true → e ≠ .integerOverflow)

/-- An Aeneas result and the JavaScript outcomes at each fuel: a value gives an
outcome related by `Q` from some fuel on, a claimed failure a panic. -/
def Sim {α : Type} (lax : Bool) (Q : α → Outcome → Prop) (r : Result α) (o : Nat → Outcome) : Prop :=
  (∀ v, r = .ok v → ∃ o0, Q v o0 ∧ Ev fun f => o f = o0) ∧
  (∀ e, r = .fail e → Claim lax e → Ev fun f => o f = .panic)

mutual
/-- A returned nested record: objects with the record's field names, down to scalars. -/
def RVRel (tab : Tab) (ctx : Ctx) : AValue → RVal → Prop
  | v, .val w => Enc ctx v w
  | v, .obj fs => ∃ id vs, v = .record id vs ∧ tab.names id = some (rvKeys fs) ∧ RVsRel tab ctx vs fs
def RVsRel (tab : Tab) (ctx : Ctx) : List AValue → RVals → Prop
  | [], .nil => True
  | v :: vs, .cons _ x rest => RVRel tab ctx v x ∧ RVsRel tab ctx vs rest
  | _, _ => False
end

/-- A returned value: a JavaScript value, or an object with the record's field names and values. -/
def VRel (tab : Tab) (ctx : Ctx) (v : AValue) : Outcome → Prop
  | .ok w => Enc ctx v w
  | .record fs => (∃ id vs, v = .record id vs ∧ tab.names id = some (fs.map Prod.fst) ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) fs vs) ∨
    -- `Some(x)` is a fresh `{ value: x }`.
    (∃ x w, v = .optSome x ∧ fs = [("value", w)] ∧ Enc ctx x w) ∨
    -- A payload enum is `{ $tag: "Variant", field: value, … }`.
    (∃ id vs vw w0, ∃ k : Nat, ∃ nm fl xs ws, v = .record id vs ∧ tab.views id = some vw ∧
      vs.head? = some w0 ∧ Enc ctx w0 (.num k) ∧ vw[k]? = some (nm, fl) ∧ pick vs fl = some xs ∧
      fs = ("$tag", .str nm) :: ws ∧ ws.map Prod.fst = fl.map Prod.fst ∧
      List.Forall₂ (fun p x => Enc ctx x p.2) ws xs)
  | .obj rv => RVRel tab ctx v (.obj rv)
  | _ => False

/-- A loop step: `continue` is `next` with the new state, `done` is `exit` with a
state from which the done value reads back. -/
def SQ (ctx : Ctx) (JL : List Value) (k : Nat) (r : Ent) :
    ControlFlow (List AValue) AValue → Outcome → Prop
  | .cont xs, .next ws => xs.length = k ∧ List.Forall₂ (fun w x => Enc ctx x w) ws xs
  | .done y, .exit ws => ws.length = k ∧ EntRel ctx (JL ++ ws) r y
  | _, _ => False

theorem ev_max {P Q : Nat → Prop} (hp : Ev P) (hq : Ev Q) : Ev fun f => P f ∧ Q f := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  exact ⟨max a b, fun f h => ⟨ha f (by omega), hb f (by omega)⟩⟩

theorem ev_mono {P Q : Nat → Prop} (hp : Ev P) (h : ∀ f, P f → Q f) : Ev Q := by
  obtain ⟨a, ha⟩ := hp; exact ⟨a, fun f hf => h f (ha f hf)⟩

theorem sim_undef {α : Type} (lax : Bool) (Q : α → Outcome → Prop) (o : Nat → Outcome) :
    Sim lax Q (.fail .undef) o :=
  ⟨fun v h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩

section
variable {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent} {L : List AValue}

theorem evalT_bind_at (f : Nat) (op : Op) (sa sb : SExpr) (j : Tree) :
    evalT { ctx with fuel := f } JL (.bind op sa sb j) =
      match checked op (evalE ctx JL sa) (evalE ctx JL sb) with
      | .ok v => evalT { ctx with fuel := f } (JL ++ [v]) j
      | .panic => .panic
      | _ => .stuck := by
  rw [evalT.eq_4]; simp only [evalE_fuel]
  cases checked op (evalE ctx JL sa) (evalE ctx JL sb) <;> rfl

theorem evalT_let_at (f : Nat) (e : SExpr) (j : Tree) :
    evalT { ctx with fuel := f } JL (.let_ e j) =
      match evalE ctx JL e with
      | some v => evalT { ctx with fuel := f } (JL ++ [v]) j
      | none => .stuck := by
  rw [evalT.eq_10]; simp only [evalE_fuel]
  cases evalE ctx JL e <;> rfl

/-- Checked arithmetic. -/
theorem arith_out (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (op : Op) (a b : AExpr) (sa sb : SExpr)
    (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true) :
    (∀ y, AeneasScalar.evalCalls calls P L (if op = .add then .add a b else .sub a b) = .ok y →
      ∃ w, checked op (evalE ctx JL sa) (evalE ctx JL sb) = .ok w ∧ Enc ctx y w ∧
        (op = .add → evalE ctx JL (.plus sa sb) = some w)) ∧
    (∀ e, AeneasScalar.evalCalls calls P L (if op = .add then .add a b else .sub a b) = .fail e → e ≠ .undef →
      e = .integerOverflow ∧ checked op (evalE ctx JL sa) (evalE ctx JL sb) = .panic) := by
  have undef : ∀ e, (Result.fail Error.undef : Result AValue) = .fail e → e ≠ .undef → False := by
    intro e h ne; simp at h; exact ne h.symm
  cases hva : AeneasScalar.evalExpr P L a with
  | none =>
    cases op <;> simp only [AeneasScalar.evalCalls, hva, reduceCtorEq, ite_true, ite_false] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩
  | some va =>
  cases hvb : AeneasScalar.evalExpr P L b with
  | none =>
    cases op <;> cases va <;> simp only [AeneasScalar.evalCalls, hva, hvb, reduceCtorEq, ite_true, ite_false] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩
  | some vb =>
  obtain ⟨wa, ea, enca⟩ := readE_sound_c hP hL ha hva
  obtain ⟨wb, eb, encb⟩ := readE_sound_c hP hL hb hvb
  cases va <;> cases vb <;>
    (try (cases op <;> simp only [AeneasScalar.evalCalls, hva, hvb, reduceCtorEq, ite_true, ite_false] <;>
      exact ⟨fun y h => by simp at h, fun e h ne => (undef e h ne).elim⟩))
  rename_i x y
  simp [Enc] at enca encb; subst enca encb
  rw [ea, eb]
  have hb : 0 ≤ (x.val : Int) ∧ (x.val : Int) ≤ u32Max ∧ 0 ≤ (y.val : Int) ∧ (y.val : Int) ≤ u32Max :=
    ⟨by omega, u32_val_le x, by omega, u32_val_le y⟩
  cases op with
  | add =>
    simp only [AeneasScalar.evalCalls, hva, hvb, ite_true]
    by_cases room : x.val + y.val ≤ U32.max
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.add_ok x y room
      have c : 0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      refine ⟨_, rfl, by simp [Enc, Op.apply, hzv], fun _ => ?_⟩
      simp only [evalE, ea, eb]
      have : (x.val : Int) + y.val ≤ u32Max := by simpa [Op.apply] using c.2
      simp [this, Op.apply]
    · have c : ¬ (0 ≤ Op.add.apply x.val y.val ∧ Op.add.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; unfold u32Max; rw [AeneasJsCoreSound.u32_max] at room; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.add_fail x y (by omega), Functor.map] at hv,
        fun e he _ => ⟨?_, AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
      simp [AeneasJsCoreSound.add_fail x y (by omega), Functor.map] at he; exact he.symm
  | sub =>
    simp only [AeneasScalar.evalCalls, hva, hvb, reduceCtorEq, ite_false]
    by_cases room : y.val ≤ x.val
    · obtain ⟨z, hz, hzv⟩ := AeneasJsCoreSound.sub_ok x y room
      have c : 0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max := by
        simp only [Op.apply]; have := u32_val_le x; omega
      refine ⟨fun v hv => ?_, fun e he _ => by simp [hz, Functor.map] at he⟩
      simp [hz, Functor.map] at hv; subst hv
      rw [AeneasJsCoreSound.checked_ok _ _ _ hb c]
      exact ⟨_, rfl, by simp [Enc, Op.apply]; omega, fun h => by cases h⟩
    · have c : ¬ (0 ≤ Op.sub.apply x.val y.val ∧ Op.sub.apply x.val y.val ≤ u32Max) := by
        simp only [Op.apply]; omega
      refine ⟨fun v hv => by simp [AeneasJsCoreSound.sub_fail x y (by omega), Functor.map] at hv,
        fun e he _ => ⟨?_, AeneasJsCoreSound.checked_panic _ _ _ hb c⟩⟩
      simp [AeneasJsCoreSound.sub_fail x y (by omega), Functor.map] at he; exact he.symm

end

section
variable {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent} {L : List AValue}
variable {α : Type} {lax : Bool} {Q : α → Outcome → Prop}

/-- Sequencing: each Aeneas value of the first step is simulated by the rest. -/
theorem sim_seq {x : Result AValue} {g : AValue → Result α} {o : Nat → Outcome}
    (hok : ∀ y, x = .ok y → Sim lax Q (g y) o)
    (hfail : ∀ e, x = .fail e → Claim lax e → Ev fun f => o f = .panic) :
    Sim lax Q (do let y ← x; g y) o := by
  constructor
  · intro v hv
    obtain ⟨y, hx, hg⟩ := AeneasJsCoreSound.bind_eq_ok x g v hv
    exact (hok y hx).1 v hg
  · intro e he c
    rcases AeneasJsCoreSound.bind_eq_fail x g e he with hx | ⟨y, hx, hg⟩
    · exact hfail e hx c
    · exact (hok y hx).2 e hg c

theorem sim_ret (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (e : AExpr) (r : Ent) (hr : readR penv env e = some r) (g : AValue → Result α) (o : Nat → Outcome)
    (hK : ∀ y, EntRel ctx JL r y → Sim lax Q (g y) o) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.ret e); g y) o := by
  refine sim_seq (fun y hy => ?_) (fun e' he c => ?_)
  · simp only [AeneasScalar.evalCalls] at hy
    cases hv : AeneasScalar.evalExpr P L e <;> simp [hv] at hy
    subst hy
    exact hK _ (readR_sound ctx P JL penv env L hP hL e r hr _ hv)
  · simp only [AeneasScalar.evalCalls] at he
    cases hv : AeneasScalar.evalExpr P L e <;> simp [hv] at he
    exact absurd he.symm c.1

theorem sim_arith (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (op : Op) (a b : AExpr) (sa sb : SExpr) (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (if op = .add then .add a b else .sub a b); g y)
      fun f => evalT { ctx with fuel := f } JL (.bind op sa sb j) := by
  have A := arith_out (ctx := ctx) calls hP hL op a b sa sb ha hb
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨w, hw, enc, -⟩ := A.1 y hy
    have := hK y w enc
    simp only [evalT_bind_at, hw]
    exact this
  · obtain ⟨-, hp⟩ := A.2 e he c.1
    exact ⟨0, fun f _ => by simp only [evalT_bind_at, hp]⟩

/-- `sa + sb` stays in range: `sa` is below `u32::MAX` and `sb` is one. -/
def NoOv (ctx : Ctx) (JL : List Value) (sa sb : SExpr) : Prop :=
  ∃ n : Nat, evalE ctx JL sa = some (.num n) ∧ (n : Int) < u32Max ∧ evalE ctx JL sb = some (.num 1)

theorem sim_plus (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (a b : AExpr) (sa sb : SExpr) (ha : eqc (readE penv env a) sa = true) (hb : eqc (readE penv env b) sb = true)
    (hno : lax = true ∨ NoOv ctx JL sa sb)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.add a b); g y)
      fun f => evalT { ctx with fuel := f } JL (.let_ (.plus sa sb) j) := by
  have A := arith_out (ctx := ctx) calls hP hL .add a b sa sb ha hb
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨w, -, enc, hw⟩ := A.1 y (by simpa using hy)
    have := hK y w enc
    simp only [evalT_let_at, hw rfl]
    exact this
  · obtain ⟨ho, hp⟩ := A.2 e (by simpa using he) c.1
    rcases hno with hlax | ⟨n, hn, hlt, h1⟩
    · exact absurd ho (c.2.2 hlax)
    · rw [hn, h1] at hp
      simp only [checked, Op.apply] at hp
      have c1 : (0:Int) ≤ n ∧ (n:Int) ≤ u32Max ∧ (0:Int) ≤ 1 ∧ (1:Int) ≤ u32Max := by
        unfold u32Max at *; omega
      have c2 : (0:Int) ≤ n + 1 ∧ (n:Int) + 1 ≤ u32Max := by unfold u32Max at *; omega
      simp [c1, c2] at hp

theorem sim_byte (calls : AeneasScalar.CallResolver) (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (p q : Nat) (hq : penv[p]? = some (.scalar (.param q))) (i : AExpr) (si : SExpr) (hi : eqc (readE penv env i) si = true)
    (j : Tree) (g : AValue → Result α)
    (hK : ∀ y w, Enc ctx y w → Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ [w]) j) :
    Sim lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteSliceGet (.param p) i); g y)
      fun f => evalT { ctx with fuel := f } JL (.let_ (.byteAt q si) j) := by
  simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  cases hpp : P[p]? with
  | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
  | some pv =>
  cases hvi : AeneasScalar.evalExpr P L i with
  | none => cases pv <;> simp only [bind_tc_fail] <;> exact sim_undef _ _ _
  | some vi =>
  cases pv <;> cases vi <;> (try (simp only [bind_tc_fail]; exact sim_undef _ _ _))
  rename_i sl ix
  obtain ⟨w, hw, a, rfl, ha, hlen⟩ := hP p _ _ hpp hq
  simp only [evalE] at hw
  obtain ⟨wi, ewi, enci⟩ := readE_sound_c hP hL hi hvi
  simp [Enc] at enci
  obtain ⟨rfl, -⟩ := enci
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq]
  cases hx : sl.val[ix.val]? with
  | none =>
    simp only [bind_tc_fail]
    exact ⟨fun v hv => by simp at hv, fun e he c => by simp at he; exact absurd he.symm c.2.1⟩
  | some x =>
    simp only [bind_tc_ok, Functor.map, pure_tc_eq]
    have hb : (List.map (·.val) sl.val)[ix.val]? = some x.val := by simp [hx]
    have hx255 : x.val ≤ 255 := by have := x.hBounds; simp [U8.size] at this; omega
    have ev : evalE ctx JL (.byteAt q si) = some (.num x.val) := by
      rw [evalE.eq_14]
      simp [bytesOf, hw, ha, ewi, hb, hx255]
    simp only [evalT_let_at, ev]
    exact hK (.byte x) (.num x.val) rfl

end

/-! ## Loops -/

theorem iterate_next {s a : List Value → Outcome} {c : Nat} {vs vs' : List Value} (h : s vs = .next vs') :
    iterate s a (c + 1) vs = iterate s a c vs' := by simp [iterate, h]

theorem iterate_exit {s a : List Value → Outcome} {c : Nat} {vs vs' : List Value} (h : s vs = .exit vs') :
    iterate s a (c + 1) vs = a vs' := by simp [iterate, h]

theorem iterate_panic {s a : List Value → Outcome} {c : Nat} {vs : List Value} (h : s vs = .panic) :
    iterate s a (c + 1) vs = .panic := by simp [iterate, h]

/-- A state of Aeneas values and the JavaScript state that encodes it. -/
def StRel (ctx : Ctx) (ws : List Value) (xs : List AValue) : Prop := List.Forall₂ (fun w x => Enc ctx x w) ws xs

/-- **Loops.** If every step of an Aeneas loop is simulated by the JavaScript loop
body, from every pair of related states, then the whole loop is: a returned
value is an exit from a state that reads it back, and a claimed failure a panic. -/
theorem sim_loop {ctx : Ctx} {lax : Bool} {JL : List Value} {k : Nat} {r : Ent} {body' : Tree}
    (stepA : List AValue → Result (ControlFlow (List AValue) AValue))
    (hS : ∀ xs ws, xs.length = k → StRel ctx ws xs →
      Sim lax (SQ ctx JL k r) (stepA xs) fun f => evalT { ctx with fuel := f } (JL ++ ws) body') :
    ∀ xs ws, xs.length = k → StRel ctx ws xs →
      (∀ y, loop stepA xs = .ok y → ∃ ws', ws'.length = k ∧ EntRel ctx (JL ++ ws') r y ∧
        Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c ws = aft ws') ∧
      (∀ e, loop stepA xs = .fail e → Claim lax e →
        Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c ws = .panic) := by
  let step (f : Nat) (vs : List Value) := evalT { ctx with fuel := f } (JL ++ vs) body'
  let Inv (xs : List AValue) : Prop := xs.length = k ∧ ∃ ws, StRel ctx ws xs
  let Q (xs : List AValue) (y : AValue) : Prop := ∀ ws, StRel ctx ws xs → ∃ ws', ws'.length = k ∧
    EntRel ctx (JL ++ ws') r y ∧ Ev2 fun f c => ∀ aft, iterate (step f) aft c ws = aft ws'
  let R (xs : List AValue) (e : Error) : Prop := Claim lax e → ∀ ws, StRel ctx ws xs →
    Ev2 fun f c => ∀ aft, iterate (step f) aft c ws = .panic
  have main := AeneasLoop.loop_pc Inv R Q stepA (by
    intro x ⟨hlen, ws0, hws0⟩
    refine AeneasLoop.pc_of _ (fun cf hcf => ?_) (fun e he => ?_)
    · cases cf with
      | cont x' =>
        have next_of : ∀ ws, StRel ctx ws x → ∃ ws1, x'.length = k ∧ StRel ctx ws1 x' ∧
            Ev fun f => step f ws = .next ws1 := by
          intro ws hws
          obtain ⟨o0, hq, hev⟩ := (hS x ws hlen hws).1 _ hcf
          cases o0 <;> simp [SQ] at hq
          rename_i ws1
          exact ⟨ws1, hq.1, hq.2, hev⟩
        obtain ⟨ws1, hl1, hr1, -⟩ := next_of ws0 hws0
        refine ⟨⟨hl1, ws1, hr1⟩, fun e hR c ws hws => ?_, fun y hQ ws hws => ?_⟩
        · obtain ⟨ws1, -, hr1, f1, hf1⟩ := next_of ws hws
          obtain ⟨f2, hf2⟩ := hR c ws1 hr1
          refine ⟨max f1 f2 + 1, fun f c hf hc aft => ?_⟩
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [iterate_next (hf1 f (by omega))]
          exact hf2 f c' (by omega) (by omega) aft
        · obtain ⟨ws1, -, hr1, f1, hf1⟩ := next_of ws hws
          obtain ⟨ws', hl', he', f2, hf2⟩ := hQ ws1 hr1
          refine ⟨ws', hl', he', max f1 f2 + 1, fun f c hf hc aft => ?_⟩
          obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
          rw [iterate_next (hf1 f (by omega))]
          exact hf2 f c' (by omega) (by omega) aft
      | done y =>
        intro ws hws
        obtain ⟨o0, hq, f1, hf1⟩ := (hS x ws hlen hws).1 _ hcf
        cases o0 <;> simp [SQ] at hq
        rename_i ws'
        refine ⟨ws', hq.1, hq.2, f1 + 1, fun f c hf hc aft => ?_⟩
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        exact iterate_exit (hf1 f (by omega))
    · intro c ws hws
      obtain ⟨f1, hf1⟩ := (hS x ws hlen hws).2 e he c
      refine ⟨f1 + 1, fun f c hf hc aft => ?_⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact iterate_panic (hf1 f (by omega)))
  intro xs ws hlen hws
  have pc := main xs ⟨hlen, ws, hws⟩
  exact ⟨fun y hy => AeneasLoop.pc_ok pc hy ws hws, fun e he c => AeneasLoop.pc_fail pc he c ws hws⟩

/-! ## Loop state, exits and returned values -/

section
variable {ctx : Ctx}

theorem forall2_evalAll {JL : List Value} :
    ∀ {ss : List SExpr} {xs : List AValue}, List.Forall₂ (Den ctx JL) ss xs →
      ∃ ws, evalAll ctx JL ss = some ws ∧ StRel ctx ws xs
  | [], [], .nil => ⟨[], rfl, .nil⟩
  | _ :: _, _ :: _, .cons ⟨w, hw, e⟩ t => by
    obtain ⟨ws, hws, r⟩ := forall2_evalAll t
    exact ⟨w :: ws, by simp [evalAll, hw, hws, Bind.bind, Option.bind, Pure.pure], .cons e r⟩

theorem stateVars_getElem? (base k i : Nat) :
    (stateVars base k)[i]? = if i < k then some (.local (base + i)) else none := by
  simp only [stateVars, List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem stateEnv_length (base k : Nat) : (stateEnv base k).length = k := by simp [stateEnv, stateVars]

theorem localsRel_state {JL : List Value} {env : List Ent} {L : List AValue} (hL : LocalsRel ctx JL env L)
    {ws : List Value} {xs : List AValue} (hs : StRel ctx ws xs) :
    LocalsRel ctx (JL ++ ws) (env ++ stateEnv JL.length xs.length) (L ++ xs) := by
  refine ⟨by simp [hL.1, stateEnv_length], fun i v e hv he => ?_⟩
  by_cases hi : i < L.length
  · rw [List.getElem?_append_left hi] at hv
    rw [List.getElem?_append_left (by rw [hL.1]; exact hi)] at he
    exact entRel_append ws (hL.2 i v e hv he)
  · rw [List.getElem?_append_right (by omega)] at hv
    rw [List.getElem?_append_right (by rw [hL.1]; omega), hL.1] at he
    have hj : i - L.length < xs.length := (List.getElem?_eq_some_iff.mp hv).1
    simp only [stateEnv, List.getElem?_map, stateVars_getElem?, hj, ite_true, Option.map_some,
      Option.some.injEq] at he
    subst he
    obtain ⟨hlen, hall⟩ := List.forall₂_iff_get.mp hs
    have hw : i - L.length < ws.length := by omega
    have := hall (i - L.length) hw (by omega)
    simp only [List.get_eq_getElem] at this
    rw [(List.getElem?_eq_some_iff.mp hv).2] at this
    refine ⟨ws[i - L.length], ?_, this⟩
    simp only [evalE]
    rw [List.getElem?_append_right (by omega)]
    simp [hw]

theorem evalAll_stateVars (JL ws X : List Value) :
    evalAll ctx (JL ++ ws ++ X) (stateVars JL.length ws.length) = some ws := by
  have h : ∀ (i : Nat) (rest : List Value), i + rest.length = ws.length → ws.drop i = rest →
      evalAll ctx (JL ++ ws ++ X) ((List.range' i rest.length).map fun j => SExpr.local (JL.length + j)) = some rest := by
    intro i rest
    induction rest generalizing i with
    | nil => intro _ _; rfl
    | cons w rest ih =>
      intro hl hd
      have hi : i < ws.length := by simp at hl; omega
      have hwi : ws[i] = w := by
        have := congrArg List.head? hd
        simp [List.head?_drop, hi] at this; exact this
      simp only [List.length_cons, List.range'_succ, List.map_cons, evalAll]
      have e1 : evalE ctx (JL ++ ws ++ X) (.local (JL.length + i)) = some w := by
        simp only [evalE, List.append_assoc]
        rw [List.getElem?_append_right (by omega)]
        simp [List.getElem?_append_left hi, hwi, List.getElem?_eq_getElem hi]
      rw [e1, ih (i + 1) (by simp at hl; omega) (by rw [← List.drop_drop, hd]; rfl)]
      rfl
  have := h 0 ws (by simp) (by simp)
  simpa [stateVars, List.range_eq_range'] using this

/-- An exit whose state reads back the done value. -/
theorem exit_entRel {JL ws X : List Value} {r : Ent} {y : AValue} (hb : r.below (JL.length + ws.length) = true)
    (h : EntRel ctx (JL ++ ws ++ X) r y) : EntRel ctx (JL ++ ws) r y :=
  entRel_prefix X (by simpa using hb) h

theorem fields_rel {JL : List Value} :
    ∀ (fs : List (Name × SExpr)) (vs : List AValue), List.Forall₂ (Den ctx JL) (fs.map Prod.snd) vs →
      ∃ out, evalFieldsE ctx JL fs = some out ∧ out.map Prod.fst = fs.map Prod.fst ∧
        List.Forall₂ (fun p x => Enc ctx x p.2) out vs
  | [], [], .nil => ⟨[], rfl, rfl, .nil⟩
  | (k, s) :: fs, _ :: vs, .cons ⟨w, hw, e⟩ t => by
    obtain ⟨out, ho, hn, hr⟩ := fields_rel fs vs t
    exact ⟨(k, w) :: out, by simp [evalFieldsE, hw, ho, Bind.bind, Option.bind, Pure.pure], by simp [hn],
      .cons e hr⟩

mutual
theorem nOk_sound (tab : Tab) {JL : List Value} {r : NRec} {e : RExpr} (hr : nOk tab r e = true)
    {y : AValue} (h : NRel ctx JL r y) : ∃ rv, evalRE ctx JL e = some rv ∧ RVRel tab ctx y rv := by
  match r, e, hr, h with
  | .val s, .val s', hr, h =>
    simp only [nOk, beq_iff_eq] at hr
    obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hr, canon_eval]) h
    exact ⟨.val w, by simp [evalRE, hw], e⟩
  | .node id fs, .obj rf, hr, ⟨vs, hv, hf⟩ =>
    simp only [nOk, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨rvs, h1, h2, h3⟩ := nsOk_sound tab hr.2 hf
    exact ⟨.obj rvs, by simp [evalRE, h1], id, vs, hv, by rw [hr.1, h2], h3⟩
  | .val _, .obj _, hr, _ => simp [nOk] at hr
  | .node .., .val _, hr, _ => simp [nOk] at hr
theorem nsOk_sound (tab : Tab) {JL : List Value} {r : NRecs} {e : RFields} (hr : nsOk tab r e = true)
    {ys : List AValue} (h : NsRel ctx JL r ys) :
    ∃ rvs, evalRF ctx JL e = some rvs ∧ rvKeys rvs = rfKeys e ∧ RVsRel tab ctx ys rvs := by
  match r, e, hr, h with
  | .nil, .nil, _, h =>
    simp only [NsRel] at h; subst h
    exact ⟨.nil, rfl, rfl, trivial⟩
  | .cons x xs, .cons k e rest, hr, ⟨v, vs', hv, hx, hrest⟩ =>
    simp only [nsOk, Bool.and_eq_true] at hr
    obtain ⟨rv, e1, r1⟩ := nOk_sound tab hr.1 hx
    obtain ⟨rvs, e2, k2, r2⟩ := nsOk_sound tab hr.2 hrest
    subst hv
    exact ⟨.cons k rv rvs, by simp [evalRF, e1, e2, Bind.bind, Option.bind, Pure.pure], by simp [rvKeys, rfKeys, k2],
      r1, r2⟩
  | .nil, .cons .., hr, _ => simp [nsOk] at hr
  | .cons .., .nil, hr, _ => simp [nsOk] at hr
end

theorem forall2_getElem? {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β} (i : Nat) {a : α},
    List.Forall₂ R xs ys → xs[i]? = some a → ∃ b, ys[i]? = some b ∧ R a b
  | _ :: _, _ :: _, 0, a, .cons r _, h => by simp at h; subst h; exact ⟨_, rfl, r⟩
  | _ :: _, _ :: _, i + 1, a, .cons _ t, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact forall2_getElem? i t h
  | [], [], _, _, .nil, h => by simp at h

theorem pick_rel {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (hr : List.Forall₂ R xs ys) :
    ∀ (fl : List (Name × Nat)) {zs : List α}, pick xs fl = some zs →
      ∃ bs, pick ys fl = some bs ∧ List.Forall₂ R zs bs
  | [], zs, h => by simp only [pick, Option.some.injEq] at h; subst h; exact ⟨[], rfl, .nil⟩
  | q :: fl, zs, h => by
    simp only [pick] at h
    split at h
    · rename_i a zs' ha hp
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨b, hb, r⟩ := forall2_getElem? q.2 hr ha
      obtain ⟨bs, hbs, rs⟩ := pick_rel hr fl hp
      exact ⟨b :: bs, by simp [pick, hb, hbs], .cons r rs⟩
    · cases h

theorem payOk_sound (tab : Tab) {JL : List Value} {id : Nat} {ss : List SExpr} {fs : List (Name × SExpr)}
    (hr : payOk tab id ss fs = true) {vs : List AValue} (hf : List.Forall₂ (Den ctx JL) ss vs) :
    ∃ out, evalFieldsE ctx JL fs = some out ∧ VRel tab ctx (.record id vs) (.record out) := by
  match fs, hr with
  | (key, .str nm') :: rest, hr =>
    simp only [payOk] at hr
    split at hr
    · rename_i vw k hv hk
      split at hr
      · rename_i nm fl hnm
        split at hr
        · rename_i sl hsl
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨⟨⟨hkey, hnm⟩, hkeys⟩, hc⟩ := hr
          subst hkey hnm
          cases ss with
          | nil => simp at hk
          | cons t ss' =>
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hk
            cases hf with
            | cons d0 hf' =>
              rename_i v0 vs'
              obtain ⟨w0, hw0, e0⟩ := d0
              have hw : w0 = .num k := by
                rw [← canon_eval, hk] at hw0; simp only [evalE] at hw0
                split at hw0
                · exact (Option.some.inj hw0).symm
                · cases hw0
              subst hw
              obtain ⟨xs, hxs, hrel⟩ := pick_rel (List.Forall₂.cons ⟨_, hw0, e0⟩ hf') fl hsl
              have hd : List.Forall₂ (Den ctx JL) (rest.map Prod.snd) xs :=
                forall2_same (sameE_of_canon hc.symm) hrel
              obtain ⟨out, ho, hn, hrel'⟩ := fields_rel rest xs hd
              refine ⟨("$tag", .str nm') :: out, ?_, .inr (.inr ⟨id, v0 :: vs', vw, v0, k, nm', fl, xs, out,
                rfl, hv, rfl, e0, hnm, hxs, rfl, by rw [hn, hkeys], hrel'⟩)⟩
              simp [evalFieldsE, evalE, ho, Bind.bind, Option.bind, Pure.pure]
        · cases hr
      · cases hr
    · cases hr

theorem retOk_sound (tab : Tab) {JL : List Value} {r : Ent} {j : Tree} (hr : retOk tab r j = true)
    {y : AValue} (h : EntRel ctx JL r y) :
    ∃ o0, VRel tab ctx y o0 ∧ ∀ f, evalT { ctx with fuel := f } JL j = o0 := by
  cases r <;> cases j <;> simp only [retOk, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, reduceCtorEq] at hr
  · rename_i s s'
    obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hr, canon_eval]) h
    exact ⟨.ok w, e, fun f => by rw [evalT.eq_1, evalE_fuel, hw]⟩
  · rename_i id ss fs
    obtain ⟨vs, rfl, hf⟩ := h
    rcases hr with ⟨hn, hc⟩ | hp
    · obtain ⟨out, ho, hnames, hrel⟩ := fields_rel fs vs (forall2_same (sameE_of_canon hc) hf)
      refine ⟨.record out, .inl ⟨id, vs, rfl, by rw [hn, hnames], hrel⟩, fun f => ?_⟩
      rw [evalT.eq_9, evalFieldsE_fuel, ho]
    · obtain ⟨out, ho, hv⟩ := payOk_sound tab hp hf
      exact ⟨.record out, hv, fun f => by rw [evalT.eq_9, evalFieldsE_fuel, ho]⟩
  · rename_i s'
    simp only [EntRel] at h; subst h
    refine ⟨.ok .null, by simp [VRel, Enc], fun f => ?_⟩
    rw [evalT.eq_1, evalE_fuel, ← canon_eval, hr]; rfl
  · rename_i s fs
    obtain ⟨x, rfl, hx⟩ := h
    match fs, hr with
    | [(k, s')], hr =>
      simp only [List.cons.injEq, and_true, Bool.and_eq_true, beq_iff_eq] at hr
      obtain ⟨rfl, hc⟩ := hr
      obtain ⟨w, hw, e⟩ := den_same (a := s) (b := s') (fun ps lv => by rw [← canon_eval ps lv s, hc, canon_eval]) hx
      refine ⟨.record [("value", w)], .inr (.inl ⟨x, w, rfl, rfl, e⟩), fun f => ?_⟩
      rw [evalT.eq_9, evalFieldsE_fuel]
      simp [evalFieldsE, hw, Bind.bind, Option.bind, Pure.pure]
  · rename_i r fs
    obtain ⟨rv, hrv, hrel⟩ := nOk_sound tab (e := .obj fs) hr h
    cases rv with
    | val w => simp [evalRE] at hrv
    | obj rvs =>
      simp only [evalRE, Option.map_eq_some_iff, RVal.obj.injEq, exists_eq_right] at hrv
      refine ⟨.obj rvs, hrel, fun f => ?_⟩
      rw [evalT.eq_11, evalRF_fuel, hrv]

end

/-! ## Entering and leaving a loop -/

/-- What a whole loop gives: a returned value is an exit from a state that reads
it back, and a claimed failure a panic. -/
def LoopOut (ctx : Ctx) (lax : Bool) (JL : List Value) (k : Nat) (r : Ent) (init' : List SExpr) (body' : Tree)
    (m : Result AValue) : Prop :=
  (∀ y, m = .ok y → ∃ vs0 ws', evalAll ctx JL init' = some vs0 ∧ ws'.length = k ∧ EntRel ctx (JL ++ ws') r y ∧
    Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c vs0 = aft ws') ∧
  (∀ e, m = .fail e → Claim lax e → ∃ vs0, evalAll ctx JL init' = some vs0 ∧
    Ev2 fun f c => ∀ aft, iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body') aft c vs0 = .panic)

theorem readEs_length {penv : List Ent} {env : List Ent} :
    ∀ {es : List AExpr} {ss : List SExpr}, readEs penv env es = some ss → ss.length = es.length
  | [], ss, h => by simp [readEs] at h; subst h; rfl
  | e :: es, ss, h => by
    simp only [readEs, List.mapM_cons, Bind.bind, Option.bind] at h
    cases he : readE penv env e <;> simp [he] at h
    cases hes : es.mapM (readE penv env) <;> simp [hes, Pure.pure] at h
    subst h
    simp [readEs_length (es := es) hes]

theorem loopHead_spec {penv : List Ent} {env : List Ent} {n : Nat} {init : List AExpr}
    {body : AeneasScalar.LoopStep} {init' : List SExpr} {r : Ent} (h : loopHead penv env n init body init' = some r) :
    eqcs (readEs penv env init) init' = true ∧ r.below (n + init.length) = true := by
  unfold loopHead at h
  split at h
  · rename_i hr
    split at h
    · split at h
      · simp at h; subst h; exact ⟨hr, by assumption⟩
      · simp at h
    · simp at h
  · simp at h

section
variable {ctx : Ctx} {lax : Bool} {α : Type} {Q : α → Outcome → Prop}

theorem loop_entry (calls : AeneasScalar.CallResolver) {P : List AValue} {JL : List Value} {penv : List Ent}
    {env : List Ent} {L : List AValue} (hP : ParamsRel ctx JL penv P)
    {init : List AExpr} {body : AeneasScalar.LoopStep} {init' : List SExpr} {body' : Tree} {r : Ent}
    (hread : eqcs (readEs penv env init) init' = true) (hL : LocalsRel ctx JL env L)
    (hS : ∀ xs ws, xs.length = init.length → StRel ctx ws xs →
      Sim lax (SQ ctx JL init.length r) (AeneasScalar.evalStepCalls calls P (L ++ xs) body)
        fun f => evalT { ctx with fuel := f } (JL ++ ws) body')
    (ty : AeneasScalar.Scalar) (sts : List AeneasScalar.Scalar) :
    LoopOut ctx lax JL init.length r init' body' (AeneasScalar.evalCalls calls P L (.loop ty sts init body)) := by
  simp only [AeneasScalar.evalCalls]
  cases hxs : AeneasScalar.evalArguments P L init with
  | none => exact ⟨fun y h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩
  | some xs0 =>
    have F := readEs_sound_c hP hL hread hxs
    obtain ⟨vs0, hev, hst⟩ := forall2_evalAll F
    have hlen : xs0.length = init.length := by
      obtain ⟨s0, h0, hl0⟩ := eqcs_length hread
      rw [← F.length_eq, ← hl0, readEs_length h0]
    have := sim_loop (stepA := fun st => AeneasScalar.evalStepCalls calls P (L ++ st) body) hS xs0 vs0 hlen hst
    exact ⟨fun y hy => by
        obtain ⟨ws', h1, h2, h3⟩ := this.1 y hy
        exact ⟨vs0, ws', hev, h1, h2, h3⟩,
      fun e he c => ⟨vs0, hev, this.2 e he c⟩⟩

theorem evalT_loop_at (JL : List Value) (f : Nat) (init' : List SExpr) (body' after : Tree) :
    evalT { ctx with fuel := f } JL (.loop init' body' after) =
      match evalAll ctx JL init' with
      | some vs => iterate (fun vs => evalT { ctx with fuel := f } (JL ++ vs) body')
          (fun vs => evalT { ctx with fuel := f } (JL ++ vs) after) f vs
      | none => .stuck := by
  rw [evalT.eq_6]; simp only [evalAll_fuel]
  cases evalAll ctx JL init' <;> rfl

theorem sim_congr_ev {x : Result α} {o1 o2 : Nat → Outcome} (h : Sim lax Q x o1) (he : Ev fun f => o2 f = o1 f) :
    Sim lax Q x o2 := by
  refine ⟨fun v hv => ?_, fun e hx c => ?_⟩
  · obtain ⟨o0, q, ev⟩ := h.1 v hv
    exact ⟨o0, q, ev_mono (ev_max ev he) fun f ⟨a, b⟩ => b.trans a⟩
  · exact ev_mono (ev_max (h.2 e hx c) he) fun f ⟨a, b⟩ => b.trans a

/-- A loop bound to the next Aeneas local, then the rest as the JavaScript `after`. -/
theorem sim_after {JL : List Value} {k : Nat} {r : Ent} {init' : List SExpr} {body' after : Tree}
    {m : Result AValue} {g : AValue → Result α} (hm : LoopOut ctx lax JL k r init' body' m)
    (hK : ∀ y ws', ws'.length = k → EntRel ctx (JL ++ ws') r y →
      Sim lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ ws') after) :
    Sim lax Q (do let y ← m; g y) fun f => evalT { ctx with fuel := f } JL (.loop init' body' after) := by
  refine sim_seq (fun y hy => ?_) (fun e he c => ?_)
  · obtain ⟨vs0, ws', hev, hl, hr, f1, hf1⟩ := hm.1 y hy
    refine sim_congr_ev (hK y ws' hl hr) ⟨f1, fun f hf => ?_⟩
    show evalT _ _ _ = _
    rw [evalT_loop_at, hev]
    exact hf1 f f hf hf _
  · obtain ⟨vs0, hev, f1, hf1⟩ := hm.2 e he c
    exact ⟨f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; exact hf1 f f hf hf _⟩

/-- A loop that is the whole result. -/
theorem sim_tail {JL : List Value} {k : Nat} {r : Ent} {init' : List SExpr} {body' after : Tree}
    {m : Result AValue} {Q' : AValue → Outcome → Prop} (hm : LoopOut ctx lax JL k r init' body' m)
    (hK : ∀ y ws', ws'.length = k → EntRel ctx (JL ++ ws') r y →
      ∃ o0, Q' y o0 ∧ ∀ f, evalT { ctx with fuel := f } (JL ++ ws') after = o0) :
    Sim lax Q' m fun f => evalT { ctx with fuel := f } JL (.loop init' body' after) := by
  refine ⟨fun y hy => ?_, fun e he c => ?_⟩
  · obtain ⟨vs0, ws', hev, hl, hr, f1, hf1⟩ := hm.1 y hy
    obtain ⟨o0, q, ho⟩ := hK y ws' hl hr
    exact ⟨o0, q, f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; dsimp only; rw [hf1 f f hf hf, ho]⟩
  · obtain ⟨vs0, hev, f1, hf1⟩ := hm.2 e he c
    exact ⟨f1, fun f hf => by show evalT _ _ _ = _; rw [evalT_loop_at, hev]; exact hf1 f f hf hf _⟩

end

/-! ## The checker is sound -/

/-- What an inlined callee check promises. -/
def CalSound (ctx : Ctx) (lax : Bool) (calls : AeneasScalar.CallResolver) (cal : Callee) : Prop :=
  ∀ penv' n f init' body' r k, cal penv' n f init' body' = some (r, k) →
    ∀ (JL : List Value) vs, JL.length = n → ParamsRel ctx JL penv' vs →
      LoopOut ctx lax JL k r init' body' (calls f vs)

theorem paramsRel_of_forall2 {ctx : Ctx} {JL : List Value} {ss : List Ent} {vs : List AValue}
    (h : List.Forall₂ (EntRel ctx JL) ss vs) : ParamsRel ctx JL ss vs := by
  intro i v s hv hs
  obtain ⟨_, hall⟩ := List.forall₂_iff_get.mp h
  have hi := (List.getElem?_eq_some_iff.mp hs)
  have hv' := (List.getElem?_eq_some_iff.mp hv)
  have := hall i hi.1 hv'.1
  simp only [List.get_eq_getElem] at this
  rw [hi.2, hv'.2] at this
  exact this

theorem branch_cond {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {c' : Cond} (hc : chkC penv env c c' = true) {b : Bool}
    (hb : AeneasScalar.evalCondition P L c = some b) : evalE ctx JL c'.expr = some (.bool b) := by
  simp only [chkC] at hc
  obtain ⟨w, hw, e⟩ := readE_sound_c hP hL hc
    (AeneasJsCoreSound.condExpr_eval P L c b hb)
  simp [Enc] at e; subst e; exact hw

theorem litC_sound {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {b b' : Bool} (hl : litC penv env c = some b')
    (hb : AeneasScalar.evalCondition P L c = some b) : b = b' := by
  simp only [litC, Option.bind_eq_some_iff] at hl
  obtain ⟨s, hs, hlit⟩ := hl
  have hc : chkC penv env c (.atom s) = true := by simp [chkC, eqc, hs, Cond.expr]
  have e1 := branch_cond hP hL hc hb
  have e2 : evalE ctx JL s = some (.bool b') := litBool_eval hlit
  simp only [Cond.expr] at e1
  rw [e1] at e2; simpa using e2

theorem evalT_branch_at {ctx : Ctx} {JL : List Value} (f : Nat) (c : Cond) (y n : Tree) {b : Bool}
    (h : evalE ctx JL c.expr = some (.bool b)) :
    evalT { ctx with fuel := f } JL (.branch c y n) =
      if b then evalT { ctx with fuel := f } JL y else evalT { ctx with fuel := f } JL n := by
  rw [evalT.eq_3, evalE_fuel, h]; cases b <;> rfl

/-- Every expression in `fs` is a number below `u32::MAX`. -/
def Facts (ctx : Ctx) (JL : List Value) (fs : List SExpr) : Prop :=
  ∀ s ∈ fs, ∃ n : Nat, evalE ctx JL s = some (.num n) ∧ (n : Int) < u32Max

theorem facts_append {ctx : Ctx} {JL : List Value} {fs : List SExpr} (X : List Value) (h : Facts ctx JL fs) :
    Facts ctx (JL ++ X) fs := fun s hs => by
  obtain ⟨n, hn, hl⟩ := h s hs
  exact ⟨n, AeneasJsCoreRead.evalE_append ctx JL X s _ hn, hl⟩

theorem facts_nil (ctx : Ctx) (JL : List Value) : Facts ctx JL [] := fun _ h => by simp at h

/-- Dropping branches that cannot be taken changes nothing. -/
theorem skipJ_eval {ctx : Ctx} {JL : List Value} {fs : List SExpr} (hF : Facts ctx JL fs) (f : Nat) (j : Tree) :
    evalT { ctx with fuel := f } JL (skipJ fs j) = evalT { ctx with fuel := f } JL j := by
  fun_induction skipJ fs j with
  | case1 y n ih => rw [ih, evalT.eq_3]; simp [Cond.expr, evalE]
  | case2 s m n' hc ih =>
    rw [ih, evalT.eq_3]
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    obtain ⟨hm, hs⟩ := hc
    obtain ⟨x, hx, hlt⟩ := hF s hs
    subst hm
    have hu : ((u32Max.toNat : Nat) : Int) = u32Max := by unfold u32Max; decide
    have h0 : (0 : Int) ≤ u32Max := by unfold u32Max; decide
    have hge : ¬ (u32Max ≤ (x : Int)) := by omega
    simp [Cond.expr, evalE, evalE_fuel, hx, hu, h0, compareNum, hge]
  | case3 => rfl
  | case4 => rfl

theorem sim_skip {α : Type} {lax : Bool} {Q : α → Outcome → Prop} {r : Result α} {ctx : Ctx}
    {JL : List Value} {fs : List SExpr} {j : Tree} (hF : Facts ctx JL fs)
    (h : Sim lax Q r fun f => evalT { ctx with fuel := f } JL (skipJ fs j)) :
    Sim lax Q r fun f => evalT { ctx with fuel := f } JL j := by
  have e : (fun f => evalT { ctx with fuel := f } JL (skipJ fs j)) = (fun f => evalT { ctx with fuel := f } JL j) :=
    funext fun f => skipJ_eval hF f j
  rw [e] at h; exact h

theorem num_bound {ctx : Ctx} {JL : List Value} {s : SExpr} {v : AValue} {m : Nat} (d : Den ctx JL s v)
    (hm : numOf v = some m) : (m : Int) ≤ u32Max := by
  obtain ⟨w, -, e⟩ := d
  cases v <;> simp [numOf] at hm <;> subst hm
  · exact u32_val_le _
  · rename_i x; have := x.hBounds; unfold u32Max; simp [U8.size, UScalarTy.numBits] at this ⊢; omega
  · exact e.2

theorem facts_branch {ctx : Ctx} {P : List AValue} {JL : List Value} {penv : List Ent} {env : List Ent}
    {L : List AValue} (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    {c : AeneasScalar.Condition} {c' : Cond} (hc : chkC penv env c c' = true)
    (hb : AeneasScalar.evalCondition P L c = some true) {fs : List SExpr} (hF : Facts ctx JL fs) :
    Facts ctx JL (newFacts penv env c ++ fs) := by
  intro s hs
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  swap; · exact hF s hs
  have he := AeneasJsCoreSound.condExpr_eval P L c true hb
  simp only [chkC] at hc
  obtain ⟨s0, h0, -⟩ := eqc_spec hc
  cases c with
  | atom e => simp [newFacts] at hs
  | less a b =>
    simp only [newFacts] at hs
    simp only [AeneasJsCoreSound.condExpr] at he h0
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, hr⟩ := less_cases he
    simp only [AeneasScalar.Value.boolean.injEq] at hr
    have hlt : n < m := by simpa using hr.symm
    cases ha : readE penv env a <;> simp only [ha, Option.toList_none, Option.toList_some, List.not_mem_nil,
      List.mem_singleton] at hs
    subst hs
    cases hbb : readE penv env b <;> simp [readE, ha, hbb, Bind.bind, Option.bind] at h0
    obtain ⟨w, hw, e⟩ := readE_sound ctx P JL penv env L hP hL a _ ha va hva
    have := num_bound (readE_sound ctx P JL penv env L hP hL b _ hbb vb hvb) hm
    exact ⟨n, by rw [hw, enc_num e hn], by omega⟩
  | greater a b =>
    simp only [newFacts] at hs
    simp only [AeneasJsCoreSound.condExpr] at he h0
    obtain ⟨va, vb, n, m, hva, hvb, hn, hm, hr⟩ := greater_cases he
    simp only [AeneasScalar.Value.boolean.injEq] at hr
    have hlt : m < n := by simpa using hr.symm
    cases hbb : readE penv env b <;> simp only [hbb, Option.toList_none, Option.toList_some, List.not_mem_nil,
      List.mem_singleton] at hs
    subst hs
    cases ha : readE penv env a <;> simp [readE, ha, hbb, Bind.bind, Option.bind] at h0
    obtain ⟨w, hw, e⟩ := readE_sound ctx P JL penv env L hP hL b _ hbb vb hvb
    have := num_bound (readE_sound ctx P JL penv env L hP hL a _ ha va hva) hn
    exact ⟨m, by rw [hw, enc_num e hm], by omega⟩

section
variable (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)

theorem chkB_ret_sound {α : Type} {Q : α → Outcome → Prop} (e : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.ret e) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.ret e); g y) fun f => evalT { ctx with fuel := f } JL j := by
    simp only [chkB] at h
    cases hr : readR penv env e <;> simp only [hr, Bool.false_eq_true] at h
    rename_i r
    refine sim_ret calls hP hL e r hr g _ fun y hy => ?_
    have := hK (env ++ [r]) [] j y (by simpa using h) (by simpa using localsRel_push hL hy)
    simpa using this

theorem arith_eq_bind (ps : Ctx) (JL : List Value) (op : Op) (a b : SExpr) :
    evalT ps JL (.arith op a b) = evalT ps JL (.bind op a b (.ret (.local JL.length))) := by
  rw [evalT.eq_2, evalT.eq_4]
  cases h : checked op (evalE ps JL a) (evalE ps JL b)
  all_goals first
    | (simp [evalT.eq_1, evalE]; done)
    | (simp only [checked] at h; split at h <;> (try split at h) <;> (try split at h) <;> simp at h)

theorem chkB_add_sound {α : Type} {Q : α → Outcome → Prop} (a b : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.add a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) (hF : Facts ctx JL fs)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.add a b); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case bind op sa sb j' =>
      cases op
      case sub => intro h; simp [chkB] at h
      case add =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .add a b sa sb ha hb j' g (fun y w enc =>
        hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      simpa using this
    case arith op sa sb =>
      cases op
      case sub => intro h; simp [chkB] at h
      case add =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .add a b sa sb ha hb (.ret (.local JL.length)) g
        (fun y w enc => hK _ [w] _ y (by simpa using hk) (localsRel_push (localsRel_append [w] hL)
          (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      refine sim_congr_ev (by simpa using this) ⟨0, fun f _ => ?_⟩
      exact arith_eq_bind _ _ _ _ _
    case let_ e j' =>
      cases e
      all_goals try (intro h; simp [chkB] at h; done)
      case plus sa sb =>
      intro h
      simp only [chkB, Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨⟨⟨hlax, ha⟩, hb⟩, hk⟩ := h
      have hno : tab.lax = true ∨ NoOv ctx JL sa sb := by
        rcases hlax with hl | hp
        · exact .inl hl
        · right
          simp only [plusOk, Bool.and_eq_true, beq_iff_eq] at hp
          obtain ⟨hb1, hm⟩ := hp
          cases ha0 : readE penv env a <;> simp only [ha0, Bool.false_eq_true] at hm
          rename_i s0
          have hs0 : s0 ∈ fs := by simpa using hm
          obtain ⟨n, hn, hlt⟩ := hF s0 hs0
          obtain ⟨sa0, hsa0, hsa⟩ := eqc_spec ha
          rw [ha0, Option.some.injEq] at hsa0; subst hsa0
          obtain ⟨sb0, hsb0, hsb⟩ := eqc_spec hb
          rw [hb1, Option.some.injEq] at hsb0; subst hsb0
          exact ⟨n, by rw [← hsa]; exact hn, hlt, by rw [← hsb]; simp [evalE, u32Max]⟩
      exact sim_plus (Q := Q) calls hP hL a b sa sb ha hb hno j' g (fun y w enc =>
        hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))

theorem chkB_sub_sound {α : Type} {Q : α → Outcome → Prop} (a b : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.sub a b) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.sub a b); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case arith op sa sb =>
      cases op
      case add => intro h; simp [chkB] at h
      case sub =>
      intro h
      simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨ha, hb⟩, hk⟩ := h
      have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .sub a b sa sb ha hb (.ret (.local JL.length)) g
        (fun y w enc => hK _ [w] _ y (by simpa using hk) (localsRel_push (localsRel_append [w] hL)
          (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
      refine sim_congr_ev (by simpa using this) ⟨0, fun f _ => ?_⟩
      exact arith_eq_bind _ _ _ _ _
    case bind op sa sb j' =>
    cases op
    case add => intro h; simp [chkB] at h
    case sub =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨ha, hb⟩, hk⟩ := h
    have := sim_arith (Q := Q) (lax := tab.lax) calls hP hL .sub a b sa sb ha hb j' g (fun y w enc =>
      hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))
    simpa using this

theorem chkB_byte_sound {α : Type} {Q : α → Outcome → Prop} (sl i : AExpr) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr) (h : chkB tab cal penv fs env JL.length (.byteSliceGet sl i) j K = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L (.byteSliceGet sl i); g y) fun f => evalT { ctx with fuel := f } JL j := by
    revert h
    cases sl
    all_goals try (intro h; simp [chkB] at h; done)
    case param p =>
    cases j
    all_goals try (intro h; simp [chkB] at h; done)
    case let_ e j' =>
    cases e
    all_goals try (intro h; simp [chkB] at h; done)
    case byteAt q si =>
    intro h
    simp only [chkB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hq, hi⟩, hk⟩ := h
    exact sim_byte (Q := Q) (lax := tab.lax) calls hP hL p q hq i si hi j' g (fun y w enc =>
      hK _ [w] j' y (by simpa using hk) (localsRel_push (localsRel_append [w] hL) (show EntRel ctx (JL ++ [w]) (.scalar (.local JL.length)) y from ⟨w, by simp [evalE], enc⟩)))

theorem chkRet_sound (e : AExpr) (penv : List Ent) (env : List Ent) (JL : List Value)
    (P L : List AValue) (j : Tree) (h : chkRet tab penv env e j = true)
    (hP : ParamsRel ctx JL penv P) (hL : LocalsRel ctx JL env L) :
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L (.ret e))
      fun f => evalT { ctx with fuel := f } JL j := by
  simp only [chkRet] at h
  cases hr : readR penv env e <;> simp [hr] at h
  rename_i r
  simp only [AeneasScalar.evalCalls]
  cases hv : AeneasScalar.evalExpr P L e with
  | none => exact sim_undef _ _ _
  | some v =>
    obtain ⟨o0, q, ho⟩ := retOk_sound tab h (readR_sound ctx P JL penv env L hP hL e r hr v hv)
    exact ⟨fun v' hv' => by simp at hv'; subst hv'; exact ⟨o0, q, 0, fun f _ => ho f⟩,
      fun e' he' => by simp at he'⟩

theorem evalCalls_call_ret (P L : List AValue) (f : String) (args : List AExpr) :
    AeneasScalar.evalCalls calls P L (.call f args) =
      (do let y ← AeneasScalar.evalCalls calls P L (.call f args)
          AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) := by
  have : (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) (.ret (.local L.length))) = Result.ok := by
    funext y; simp [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
  rw [this]; exact (_root_.bind_pure _).symm

theorem chkLeafB_chkB {penv : List Ent} {fs : List SExpr} {env : List Ent} {n : Nat} {t : AeneasScalar.Tree} {j : Tree}
    {K : List Ent → Nat → Tree → Bool} (hnb : ∀ c y no, t ≠ .branch c y no)
    (hnb2 : ∀ ty v b, t ≠ .bind ty v b) (hnm : ∀ id e arms, t ≠ .matchEnum id e arms)
    (h : chkLeafB tab cal' inl' penv fs env n t j K = true) :
    chkB tab cal penv fs env n t j K = true := by
  unfold chkLeafB at h
  split at h
  all_goals first | exact absurd rfl (hnb _ _ _) | exact absurd rfl (hnb2 _ _ _) | exact absurd rfl (hnm _ _ _) | (simp only [chkB]; done) | (simpa only [chkB] using h) | simp at h

/-- An inliner is sound: what it accepts runs as the callee does. -/
def InlSound (inl : Inliner) : Prop :=
  ∀ {α : Type} (Q : α → Outcome → Prop) (g : AValue → Result α) (penv' : List Ent) (fs : List SExpr) (JL : List Value)
    (f : String) (j : Tree) (K : List Ent → Nat → Tree → Bool) (vs : List AValue),
    inl penv' fs JL.length f j K = true → ParamsRel ctx JL penv' vs → Facts ctx JL fs →
    (∀ env' X j' y L', K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    Sim tab.lax Q (do let y ← calls f vs; g y) fun fu => evalT { ctx with fuel := fu } JL j

theorem last_entRel {env' : List Ent} {L' : List AValue} {y : AValue} {r : Ent} {JL : List Value}
    (hl : LocalsRel ctx JL env' (L' ++ [y])) (hg : env'.getLast? = some r) : EntRel ctx JL r y := by
  have hlen : env'.length = L'.length + 1 := by simpa using hl.1
  have hi : env'[L'.length]? = some r := by
    rw [List.getLast?_eq_getElem?] at hg; simpa [hlen] using hg
  exact hl.2 L'.length y r (by simp) hi

mutual
theorem chkLeafB_sound {α : Type} {Q : α → Outcome → Prop} (hcal : CalSound ctx tab.lax calls cal)
    {inl : Inliner} (hinl : InlSound tab calls ctx inl) (g : AValue → Result α) :
    ∀ (t : AeneasScalar.Tree) (penv : List Ent) (fs : List SExpr) (env : List Ent) (JL : List Value) (vs L : List AValue)
      (K : List Ent → Nat → Tree → Bool) (j : Tree),
    ParamsRel ctx JL penv vs → Facts ctx JL fs → LocalsRel ctx JL env L →
    (∀ env' X j' y L', K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    chkLeafB tab cal inl penv fs env JL.length t j K = true →
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls vs L t; g y) fun f => evalT { ctx with fuel := f } JL j
  | .branch c y no, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition vs L c with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some b =>
    have lit : ∀ jj, (match litC penv env c with
        | some true => chkLeafB tab cal inl penv fs env JL.length y jj K
        | some false => chkLeafB tab cal inl penv fs env JL.length no jj K
        | none => false) = true →
        Sim tab.lax Q (do let y ← (if b = true then AeneasScalar.evalCalls calls vs L y
          else AeneasScalar.evalCalls calls vs L no); g y) fun f => evalT { ctx with fuel := f } JL jj := by
      intro jj hj
      cases hl : litC penv env c with
      | none => simp [hl] at hj
      | some b' =>
        obtain rfl := litC_sound hP hL hl hb
        cases b
        · simp only [hl] at hj
          simp only [Bool.false_eq_true, ite_false]
          exact chkLeafB_sound hcal hinl g no penv fs env JL vs L K jj hP hF hL hK hj
        · simp only [hl] at hj
          simp only [ite_true]
          exact chkLeafB_sound hcal hinl g y penv fs env JL vs L K jj hP hF hL hK hj
    cases j
    case branch c' y' n' => ?_
    all_goals first
      | (simp only [chkLeafB] at h; exact lit _ h)
      | skip
    simp only [chkLeafB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨hc, hy⟩, hn⟩ | hlit
    rotate_right
    · exact lit _ hlit
    have ev := branch_cond hP hL hc hb
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      refine sim_congr_ev (chkLeafB_sound hcal hinl g no penv fs env JL vs L K n' hP hF hL hK hn) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c' y' n' ev]; rfl
    · simp only [ite_true]
      refine sim_congr_ev (chkLeafB_sound hcal hinl g y penv fs env JL vs L K y' hP hF hL hK hy) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c' y' n' ev]; rfl
  | .ret e, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) h
    exact chkB_ret_sound tab calls ctx _ _ penv env JL vs L j K g fs hb hP hL (fun e X j y => hK e X j y L)
  | .add a b, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) h
    exact chkB_add_sound tab calls ctx _ _ _ penv env JL vs L j K g fs hb hP hL hF (fun e X j y => hK e X j y L)
  | .sub a b, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    have hb := chkLeafB_chkB tab (fun _ _ _ _ _ => none) (by simp) (by simp) (by simp) h
    exact chkB_sub_sound tab calls ctx _ _ _ penv env JL vs L j K g fs hb hP hL (fun e X j y => hK e X j y L)
  | .panic, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    cases j <;> simp [chkLeafB] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .assertFail, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    cases j <;> simp [chkLeafB] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .bind ty v b, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    cases v
    case ret e =>
      simp only [chkLeafB] at h
      cases hr : readR penv env e <;> simp only [hr, Bool.false_eq_true] at h
      rename_i r
      simp only [AeneasScalar.evalCalls]
      cases hv : AeneasScalar.evalExpr vs L e with
      | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
      | some x =>
        simp only [bind_tc_ok]
        exact chkLeafB_sound hcal hinl g b penv fs (env ++ [r]) JL vs (L ++ [x]) K j hP hF
          (localsRel_push hL (readR_sound ctx vs JL penv env L hP hL e r hr x hv)) hK h
    all_goals try (simp [chkLeafB] at h; done)
    rename_i f args
    simp only [chkLeafB] at h
    cases hr : readRs penv env args <;> simp only [hr, Bool.false_eq_true] at h
    rename_i penv'
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalArguments vs L args with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some xs =>
      have F := readRs_sound ctx vs JL penv env L hP hL args penv' hr xs hv
      simp only []
      rw [LawfulMonad.bind_assoc]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · cases j <;> simp only [Bool.false_eq_true] at h
        rename_i init' body' after
        cases hc : cal penv' JL.length f init' body' <;> simp only [hc, Bool.false_eq_true] at h
        rename_i rk
        obtain ⟨r, k⟩ := rk
        simp only at h
        have out := hcal penv' JL.length f init' body' r k hc JL xs rfl (paramsRel_of_forall2 F)
        exact sim_after (g := fun v => do let y ← AeneasScalar.evalCalls calls vs (L ++ [v]) b; g y) out
          fun y ws' hl hr' =>
          chkLeafB_sound hcal hinl g b penv [] (env ++ [r]) (JL ++ ws') vs (L ++ [y]) K after
            (paramsRel_append ws' hP) (facts_nil _ _) (localsRel_push (localsRel_append ws' hL) hr')
            (fun env' X j' y' L' hk hl' => by
              have := hK env' (ws' ++ X) j' y' L' (by simpa [List.append_assoc] using hk)
                (by simpa [List.append_assoc] using hl')
              simpa [List.append_assoc] using this)
            (by rw [List.length_append, hl]; exact h)
      · exact hinl Q (fun v => do let y ← AeneasScalar.evalCalls calls vs (L ++ [v]) b; g y) penv' fs JL f j _ xs h
          (paramsRel_of_forall2 F) hF (fun env' X j' y L' hk hl' => by
            cases hg : env'.getLast? with
            | none => simp [hg] at hk
            | some r =>
              simp only [hg] at hk
              exact chkLeafB_sound hcal hinl g b penv [] (env ++ [r]) (JL ++ X) vs (L ++ [y]) K j'
                (paramsRel_append X hP) (facts_nil _ _)
                (localsRel_push (localsRel_append X hL) (last_entRel ctx hl' hg))
                (fun env'' X' j'' y'' L'' hk' hl'' => by
                  have := hK env'' (X ++ X') j'' y'' L'' (by simpa [List.append_assoc] using hk')
                    (by simpa [List.append_assoc] using hl'')
                  simpa [List.append_assoc] using this)
                hk)
  | .matchEnum id subj arms, penv, fs, env, JL, vs, L, K, j, hP, hF, hL, hK, h => by
    simp only [chkLeafB] at h
    cases hs : readE penv env subj with
    | none => simp [hs] at h
    | some s =>
    simp only [hs] at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr vs L subj with
    | none => simp only [AeneasScalar.evalEnumMatch, bind_tc_fail]; exact sim_undef _ _ _
    | some v =>
    obtain ⟨w, hw, enc⟩ := readE_sound ctx vs JL penv env L hP hL subj s hs v hv
    cases v <;> (try (simp only [AeneasScalar.evalEnumMatch, bind_tc_fail]; exact sim_undef _ _ _))
    rename_i actual tag
    simp only [AeneasScalar.evalEnumMatch]
    by_cases ha : actual = id
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [Enc] at enc; subst enc
      exact chkLeafArms_sound hcal hinl g arms penv fs env JL vs L K j s tag.val hP hF hL hK h hw
    · have : (actual != id) = true := by simp [ha]
      simp only [this, ite_true, bind_tc_fail]; exact sim_undef _ _ _
  | .matchEnumResult .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .matchOptionalU32 .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .matchOptionalRecord .., _, _, _, _, _, _, _, _, _, _, _, _, h | .call .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .byteSliceGet .., _, _, _, _, _, _, _, _, _, _, _, _, h | .vectorIndex .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .vectorAppend .., _, _, _, _, _, _, _, _, _, _, _, _, h | .text .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .loop .., _, _, _, _, _, _, _, _, _, _, _, _, h | .matchOption .., _, _, _, _, _, _, _, _, _, _, _, _, h
  | .matchResult .., _, _, _, _, _, _, _, _, _, _, _, _, h => by
    simp [chkLeafB] at h

theorem chkLeafArms_sound {α : Type} {Q : α → Outcome → Prop} (hcal : CalSound ctx tab.lax calls cal)
    {inl : Inliner} (hinl : InlSound tab calls ctx inl) (g : AValue → Result α) :
    ∀ (arms : List (Nat × AeneasScalar.Tree)) (penv : List Ent) (fs : List SExpr) (env : List Ent) (JL : List Value)
      (vs L : List AValue) (K : List Ent → Nat → Tree → Bool) (j : Tree) (s : SExpr) (x : Nat),
    ParamsRel ctx JL penv vs → Facts ctx JL fs → LocalsRel ctx JL env L →
    (∀ env' X j' y L', K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    chkLeafArms tab cal inl penv fs env JL.length s arms j K = true → evalE ctx JL s = some (.num x) →
    Sim tab.lax Q (do let y ← (match (AeneasScalar.evalEnumArmsCalls calls vs L arms).find? (fun arm => arm.1 == x) with
        | some (_, arm) => arm ()
        | none => .fail .undef); g y) fun f => evalT { ctx with fuel := f } JL j
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [chkLeafArms] at h
  | [(t, a)], penv, fs, env, JL, vs, L, K, j, s, x, hP, hF, hL, hK, h, hs => by
    simp only [chkLeafArms] at h
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons, List.find?_nil]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      exact chkLeafB_sound hcal hinl g a penv fs env JL vs L K j hP hF hL hK h
    · have : (t == x) = false := by simp [ht]
      simp only [this, bind_tc_fail]; exact sim_undef _ _ _
  | (t, a) :: b :: rest, penv, fs, env, JL, vs, L, K, j, s, x, hP, hF, hL, hK, h, hs => by
    simp only [chkLeafArms, Bool.or_eq_true] at h
    rcases h with h | hlit
    rotate_left
    · cases hl : litBool (.equal s (.lit t)) with
      | none => simp [hl] at hlit
      | some bb =>
        have ev := litBool_eval (ps := ctx) (lv := JL) hl
        simp only [evalE, hs] at ev
        split at ev
        · rename_i hu
          simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
          by_cases ht : t = x
          · subst ht
            have hbb : bb = true := by simpa [equalValues] using ev.symm
            subst hbb
            simp only [hl] at hlit
            simp only [beq_self_eq_true]
            exact chkLeafB_sound hcal hinl g a penv fs env JL vs L K j hP hF hL hK hlit
          · have hbb : bb = false := by
              simp [equalValues] at ev; cases bb <;> simp_all
            subst hbb
            simp only [hl] at hlit
            have : (t == x) = false := by simp [ht]
            simp only [this]
            have R := chkLeafArms_sound hcal hinl g (b :: rest) penv fs env JL vs L K j s x hP hF hL hK hlit hs
            simpa only [AeneasScalar.evalEnumArmsCalls, List.find?_cons] using R
        · simp [equalValues] at ev
    cases j <;> try (simp at h; done)
    rename_i c y no
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hc⟩, ha⟩, hr⟩ := h
    simp only [decide_eq_true_eq] at hu
    obtain ⟨s0, hs0, he⟩ := eqc_spec hc
    simp only [Option.some.injEq] at hs0; subst hs0
    have ev : evalE ctx JL c.expr = some (.bool (decide ((x : Int) = (t : Int)))) := by
      rw [← he]; simp [evalE, hs, equalValues, hu]
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      refine sim_congr_ev (chkLeafB_sound hcal hinl g a penv fs env JL vs L K y hP hF hL hK ha) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]; simp
    · have : (t == x) = false := by simp [ht]
      simp only [this]
      have R := chkLeafArms_sound hcal hinl g (b :: rest) penv fs env JL vs L K no s x hP hF hL hK hr hs
      simp only [AeneasScalar.evalEnumArmsCalls] at R
      refine sim_congr_ev R ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]
      have : decide ((x : Int) = (t : Int)) = false := by simp; omega
      rw [this]; rfl
end

theorem afterCall_sound {α : Type} {Q : α → Outcome → Prop} {JL : List Value} {env : List Ent} {L : List AValue}
    {K : List Ent → Nat → Tree → Bool} {g : AValue → Result α} (hL : LocalsRel ctx JL env L)
    (hK : ∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') :
    ∀ env' X j' y L', afterCall env K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L' ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j' := by
  intro env' X j' y L' h hl
  have hlen : env'.length = L'.length + 1 := by simpa using hl.1
  cases hg : env'.getLast? with
  | none => simp [afterCall, hg] at h
  | some r =>
    simp only [afterCall, hg] at h
    have hi : env'[L'.length]? = some r := by
      rw [List.getLast?_eq_getElem?] at hg; simpa [hlen] using hg
    have hr : EntRel ctx (JL ++ X) r y := hl.2 L'.length y r (by simp) hi
    exact hK (env ++ [r]) X j' y h (localsRel_push (localsRel_append X hL) hr)

end

/-- The unit's resolver runs each inlinable callee's tree (or refuses the arguments). -/
def FnsOk (tab : Tab) (calls : AeneasScalar.CallResolver) : Prop :=
  ∀ f t, tab.fns f = some t → ∀ vs, calls f vs = .fail .undef ∨ calls f vs = AeneasScalar.evalCalls calls vs [] t

section
variable (tab : Tab) (calls : AeneasScalar.CallResolver) (ctx : Ctx) (cal : Callee)
  (hcal : CalSound ctx tab.lax calls cal) (hfn : FnsOk tab calls)
include hcal hfn

theorem leafAt_sound : ∀ d, InlSound tab calls ctx (leafAt tab cal d)
  | 0 => by intro Q g penv' fs JL f j K vs h; simp [leafAt] at h
  | d + 1 => by
    intro Q g penv' fs JL f j K vs h hP hF hK
    simp only [leafAt] at h
    cases ht : tab.fns f <;> simp only [ht, Bool.false_eq_true] at h
    rename_i t
    have out := chkLeafB_sound tab calls ctx cal hcal (leafAt_sound d) g t penv' fs [] JL vs [] K j hP hF
      ⟨rfl, fun i v e hv _ => by simp at hv⟩ hK h
    rcases hfn f t ht vs with hu | heq
    · simp only [hu, bind_tc_fail]; exact sim_undef _ _ _
    · simp only [heq]; exact out

mutual
theorem chkT_sound : ∀ (t : AeneasScalar.Tree) (penv : List Ent) (env : List Ent) (JL : List Value)
    (P L : List AValue) (j : Tree) (fs : List SExpr), chkT tab cal penv fs env JL.length t j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    Sim tab.lax (VRel tab ctx) (AeneasScalar.evalCalls calls P L t) fun f => evalT { ctx with fuel := f } JL j
  | .ret e, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT, chkRet] at h
    cases hr : readR penv env e <;> simp [hr] at h
    rename_i r
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr P L e with
    | none => exact sim_undef _ _ _
    | some v =>
      obtain ⟨o0, q, ho⟩ := retOk_sound tab h (readR_sound ctx P JL penv env L hP hL e r hr v hv)
      exact ⟨fun v' hv' => by simp at hv'; subst hv'; exact ⟨o0, q, 0, fun f _ => ho f⟩,
        fun e' he' => by simp at he'⟩
  | .add a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .add a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa using hy)
      exact ⟨.ok w, enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .sub a b, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> try (simp [chkT] at h; done)
    rename_i op sa sb
    cases op <;> simp only [chkT, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
    obtain ⟨ha, hb⟩ := h
    have A := arith_out (ctx := ctx) calls hP hL .sub a b sa sb ha hb
    refine ⟨fun y hy => ?_, fun e he c => ?_⟩
    · obtain ⟨w, hw, enc, -⟩ := A.1 y (by simpa using hy)
      exact ⟨.ok w, enc, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hw]⟩
    · obtain ⟨-, hp⟩ := A.2 e (by simpa using he) c.1
      exact ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_2]; simp only [evalE_fuel]; rw [hp]⟩
  | .branch c y no, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition P L c with
    | none => exact sim_undef _ _ _
    | some b =>
    have lit : ∀ jj, (match litC penv env c with
        | some true => chkT tab cal penv fs env JL.length y jj
        | some false => chkT tab cal penv fs env JL.length no jj
        | none => false) = true →
        Sim tab.lax (VRel tab ctx) (if b = true then AeneasScalar.evalCalls calls P L y
          else AeneasScalar.evalCalls calls P L no) fun f => evalT { ctx with fuel := f } JL jj := by
      intro jj hj
      cases hl : litC penv env c with
      | none => simp [hl] at hj
      | some b' =>
        obtain rfl := litC_sound hP hL hl hb
        cases b
        · simp only [hl] at hj
          simp only [Bool.false_eq_true, ite_false]
          exact chkT_sound no penv env JL P L jj fs hj hP hL hF
        · simp only [hl] at hj
          simp only [ite_true]
          exact chkT_sound y penv env JL P L jj fs hj hP hL hF
    cases j
    case branch c' y' n' => ?_
    all_goals first
      | (simp only [chkT] at h; exact lit _ h)
      | skip
    simp only [chkT, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (⟨⟨hc, hy⟩, hn⟩ | hneg) | hlit
    rotate_right
    · exact lit _ hlit
    · have ev := branch_cond hP hL hc hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkT_sound no penv env JL P L _ fs hn hP hL hF)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hb hF
        refine sim_congr_ev (sim_skip hF' (chkT_sound y penv env JL P L _ _ hy hP hL hF'))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkT_sound no penv env JL P L _ fs hn hP hL hF)) ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hb hF
            refine sim_congr_ev (sim_skip hF' (chkT_sound y penv env JL P L _ _ hy hP hL hF'))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .bind ty v k, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls]
    exact chkB_sound v penv env JL P L j _ (fun y => AeneasScalar.evalCalls calls P (L ++ [y]) k) fs h hP hL hF
      (fun env' X j' y hK hL' => sim_skip (facts_append X hF)
        (chkT_sound k penv env' (JL ++ X) P (L ++ [y]) (skipJ fs j') fs hK (paramsRel_append X hP) hL'
          (facts_append X hF)))
  | .panic, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp [chkT] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .loop ty sts init body, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp only [chkT, Bool.false_eq_true] at h
    rename_i init' body' after
    cases hh : loopHead penv env JL.length init body init' <;> simp only [hh, Bool.false_eq_true] at h
    rename_i r
    simp only [Bool.and_eq_true] at h
    obtain ⟨hS, hret⟩ := h
    obtain ⟨hread, hbelow⟩ := loopHead_spec hh
    have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
      have := chkS_sound body penv JL.length init.length r (env ++ stateEnv JL.length init.length) (JL ++ ws)
        P (L ++ xs) (skipJ [] body') [] (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
        (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
        ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
      exact sim_skip (facts_nil _ _) this) ty sts
    exact sim_tail out fun y ws' _ hr => retOk_sound tab hret hr
  | .call f args, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    rw [evalCalls_call_ret calls P L f args]
    exact chkB_sound (.call f args) penv env JL P L j _ _ fs h hP hL hF
      (fun env' X j' y hK hL' => by
        rw [← hL.1]
        exact chkRet_sound tab calls ctx _ _ env' (JL ++ X) P (L ++ [y]) j' hK (paramsRel_append X hP) hL')
  | .matchEnumResult .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .matchOptionalU32 .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .matchOptionalRecord .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .assertFail, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases j <;> simp [chkT] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .byteSliceGet .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .vectorIndex .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .vectorAppend .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .text .., _, _, _, _, _, j, _, h, _, _, _ => by simp [chkT] at h
  | .matchOption subj no yes, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases subj <;> try (simp [chkT] at h; done)
    rename_i i
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
    cases hv : L[i]? with
    | none => exact sim_undef _ _ _
    | some v =>
    cases he : env[i]? with
    | none => simp [he] at h
    | some r =>
    have hr := hL.2 i v r hv he
    cases r <;> simp only [he] at h <;> try (simp at h; done)
    · simp only [EntRel] at hr; subst hr
      exact chkT_sound no penv env JL P L j fs h hP hL hF
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound yes penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF
  | .matchResult subj ok err, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    cases subj <;> try (simp [chkT] at h; done)
    rename_i i
    simp only [chkT] at h
    simp only [AeneasScalar.evalCalls, AeneasScalar.evalExpr]
    cases hv : L[i]? with
    | none => exact sim_undef _ _ _
    | some v =>
    cases he : env[i]? with
    | none => simp [he] at h
    | some r =>
    have hr := hL.2 i v r hv he
    cases r <;> simp only [he] at h <;> try (simp at h; done)
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound ok penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF
    · rename_i s
      obtain ⟨x, rfl, hx⟩ := hr
      exact chkT_sound err penv (env ++ [.scalar s]) JL P (L ++ [x]) j fs h hP
        (localsRel_push hL (show EntRel ctx JL (.scalar s) x from hx)) hF

  | .matchEnum id subj arms, penv, env, JL, P, L, j, fs, h, hP, hL, hF => by
    simp only [chkT] at h
    cases hs : readE penv env subj with
    | none => simp [hs] at h
    | some s =>
    simp only [hs] at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalExpr P L subj with
    | none => simp only [AeneasScalar.evalEnumMatch]; exact sim_undef _ _ _
    | some v =>
    obtain ⟨w, hw, enc⟩ := readE_sound ctx P JL penv env L hP hL subj s hs v hv
    cases v <;> (try (simp only [AeneasScalar.evalEnumMatch]; exact sim_undef _ _ _))
    rename_i actual tag
    simp only [AeneasScalar.evalEnumMatch]
    by_cases ha : actual = id
    · subst ha
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
      simp only [Enc] at enc; subst enc
      exact chkArms_sound arms penv env JL P L j fs s tag.val h hP hL hF hw
    · have : (actual != id) = true := by simp [ha]
      simp only [this, ite_true]; exact sim_undef _ _ _

theorem chkArms_sound : ∀ (arms : List (Nat × AeneasScalar.Tree)) (penv : List Ent) (env : List Ent)
    (JL : List Value) (P L : List AValue) (j : Tree) (fs : List SExpr) (s : SExpr) (x : Nat),
    chkArms tab cal penv fs env JL.length s arms j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs → evalE ctx JL s = some (.num x) →
    Sim tab.lax (VRel tab ctx)
      (match (AeneasScalar.evalEnumArmsCalls calls P L arms).find? (fun arm => arm.1 == x) with
        | some (_, arm) => arm ()
        | none => .fail .undef) fun f => evalT { ctx with fuel := f } JL j
  | [], _, _, _, _, _, _, _, _, _, h, _, _, _, _ => by simp [chkArms] at h
  | [(t, a)], penv, env, JL, P, L, j, fs, s, x, h, hP, hL, hF, hs => by
    simp only [chkArms] at h
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons, List.find?_nil]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      exact chkT_sound a penv env JL P L j fs h hP hL hF
    · have : (t == x) = false := by simp [ht]
      simp only [this]; exact sim_undef _ _ _
  | (t, a) :: b :: rest, penv, env, JL, P, L, j, fs, s, x, h, hP, hL, hF, hs => by
    simp only [chkArms, Bool.or_eq_true] at h
    rcases h with h | hlit
    rotate_left
    · cases hl : litBool (.equal s (.lit t)) with
      | none => simp [hl] at hlit
      | some bb =>
        have ev := litBool_eval (ps := ctx) (lv := JL) hl
        simp only [evalE, hs] at ev
        split at ev
        · rename_i hu
          simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
          by_cases ht : t = x
          · subst ht
            have hbb : bb = true := by simpa [equalValues] using ev.symm
            subst hbb
            simp only [hl] at hlit
            simp only [beq_self_eq_true]
            exact chkT_sound a penv env JL P L j fs hlit hP hL hF
          · have hbb : bb = false := by
              simp [equalValues] at ev; cases bb <;> simp_all
            subst hbb
            simp only [hl] at hlit
            have : (t == x) = false := by simp [ht]
            simp only [this]
            have R := chkArms_sound (b :: rest) penv env JL P L j fs s x hlit hP hL hF hs
            simpa only [AeneasScalar.evalEnumArmsCalls, List.find?_cons] using R
        · simp [equalValues] at ev
    cases j <;> try (simp at h; done)
    rename_i c y no
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hu, hc⟩, ha⟩, hr⟩ := h
    simp only [decide_eq_true_eq] at hu
    obtain ⟨s0, hs0, he⟩ := eqc_spec hc
    simp only [Option.some.injEq] at hs0; subst hs0
    have ev : evalE ctx JL c.expr = some (.bool (decide ((x : Int) = (t : Int)))) := by
      rw [← he]; simp [evalE, hs, equalValues, hu]
    simp only [AeneasScalar.evalEnumArmsCalls, List.find?_cons]
    by_cases ht : t = x
    · subst ht; simp only [beq_self_eq_true]
      refine sim_congr_ev (sim_skip hF (chkT_sound a penv env JL P L _ fs ha hP hL hF)) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]; simp
    · have : (t == x) = false := by simp [ht]
      simp only [this]
      have R := chkArms_sound (b :: rest) penv env JL P L _ fs s x hr hP hL hF hs
      simp only [AeneasScalar.evalEnumArmsCalls] at R
      refine sim_congr_ev (sim_skip hF R) ⟨0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT_branch_at f c y no ev]
      have : decide ((x : Int) = (t : Int)) = false := by simp; omega
      rw [this]; rfl

theorem chkS_sound : ∀ (s : AeneasScalar.LoopStep) (penv : List Ent) (base k : Nat) (r : Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (fs : List SExpr),
    chkS tab cal penv base k r fs env JL.length s j = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    ∀ (JLb : List Value), JLb.length = base → (∃ ws X, JL = JLb ++ ws ++ X ∧ ws.length = k) →
    r.below (base + k) = true →
    Sim tab.lax (SQ ctx JLb k r) (AeneasScalar.evalStepCalls calls P L s) fun f => evalT { ctx with fuel := f } JL j
  | .cont es, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    rename_i ss
    obtain ⟨hs, hk⟩ := h
    simp only [AeneasScalar.evalStepCalls]
    cases hv : AeneasScalar.evalArguments P L es with
    | none => exact sim_undef _ _ _
    | some xs =>
      have F := readEs_sound_c hP hL hs hv
      obtain ⟨ws, hev, hst⟩ := forall2_evalAll F
      have hl : xs.length = k := by
        obtain ⟨s0, h0, hl0⟩ := eqcs_length hs
        rw [← F.length_eq, ← hl0, readEs_length h0, hk]
      refine ⟨fun v hv' => ?_, fun e he => by simp at he⟩
      simp at hv'; subst hv'
      exact ⟨.next ws, ⟨hl, hst⟩, 0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_7, evalAll_fuel, hev]⟩
  | .done e, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    rename_i ss
    obtain ⟨he, rfl⟩ := h
    obtain ⟨ws, X, rfl, hk⟩ := hJ
    simp only [AeneasScalar.evalStepCalls]
    cases hv : AeneasScalar.evalExpr P L e with
    | none => exact sim_undef _ _ _
    | some y =>
      refine ⟨fun v hv' => ?_, fun e he => by simp at he⟩
      simp at hv'; subst hv'
      have er := readR_sound ctx P _ penv env L hP hL e r he y hv
      refine ⟨.exit ws, ⟨hk, exit_entRel (by rw [hb, hk]; exact hr) er⟩, 0, fun f _ => ?_⟩
      show evalT _ _ _ = _
      rw [evalT.eq_8, evalAll_fuel, ← hb, ← hk, evalAll_stateVars]
  | .branch c y no, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> try (simp [chkS] at h; done)
    rename_i c' y' n'
    simp only [chkS, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [AeneasScalar.evalStepCalls]
    cases hbb : AeneasScalar.evalCondition P L c with
    | none => exact sim_undef _ _ _
    | some b =>
    rcases h with ⟨⟨hc, hy⟩, hn⟩ | hneg
    · have ev := branch_cond hP hL hc hbb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkS_sound no penv base k r env JL P L _ fs hn hP hL hF JLb hb hJ hr)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f _ y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hbb hF
        refine sim_congr_ev (sim_skip hF' (chkS_sound y penv base k r env JL P L _ _ hy hP hL hF' JLb hb hJ hr))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f _ y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hbb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkS_sound no penv base k r env JL P L _ fs hn hP hL hF JLb hb hJ hr)) ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hbb hF
            refine sim_congr_ev (sim_skip hF' (chkS_sound y penv base k r env JL P L _ _ hy hP hL hF' JLb hb hJ hr))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .bind ty v b, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    simp only [chkS] at h
    simp only [AeneasScalar.evalStepCalls]
    exact chkB_sound v penv env JL P L j _ (fun y => AeneasScalar.evalStepCalls calls P (L ++ [y]) b) fs h hP hL hF
      (fun env' X j' y hK hL' => sim_skip (facts_append X hF) <|
        chkS_sound b penv base k r env' (JL ++ X) P (L ++ [y]) (skipJ fs j') fs hK
        (paramsRel_append X hP) hL' (facts_append X hF) JLb hb
        (by obtain ⟨ws, Y, rfl, hk⟩ := hJ; exact ⟨ws, Y ++ X, by simp, hk⟩) hr)
  | .panic, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalStepCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩
  | .matchOptionalRecord .., _, _, _, _, _, _, _, _, j, _, h, _, _, _, _, _, _, _ => by simp [chkS] at h
  | .assertFail, penv, base, k, r, env, JL, P, L, j, fs, h, hP, hL, hF, JLb, hb, hJ, hr => by
    cases j <;> simp [chkS] at h
    exact ⟨fun v hv => by simp [AeneasScalar.evalStepCalls] at hv,
      fun e he c => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩⟩

theorem chkB_sound {α : Type} {Q : α → Outcome → Prop} : ∀ (v : AeneasScalar.Tree) (penv : List Ent)
    (env : List Ent) (JL : List Value) (P L : List AValue) (j : Tree) (K : List Ent → Nat → Tree → Bool)
    (g : AValue → Result α) (fs : List SExpr), chkB tab cal penv fs env JL.length v j K = true →
    ParamsRel ctx JL penv P → LocalsRel ctx JL env L → Facts ctx JL fs →
    (∀ env' X j' y, K env' (JL ++ X).length j' = true → LocalsRel ctx (JL ++ X) env' (L ++ [y]) →
      Sim tab.lax Q (g y) fun f => evalT { ctx with fuel := f } (JL ++ X) j') →
    Sim tab.lax Q (do let y ← AeneasScalar.evalCalls calls P L v; g y) fun f => evalT { ctx with fuel := f } JL j
  | .ret e, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_ret_sound tab calls ctx cal e penv env JL P L j K g fs h hP hL hK
  | .add a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_add_sound tab calls ctx cal a b penv env JL P L j K g fs h hP hL hF hK
  | .sub a b, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => chkB_sub_sound tab calls ctx cal a b penv env JL P L j K g fs h hP hL hK
  | .byteSliceGet sl i, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK =>
    chkB_byte_sound tab calls ctx cal sl i penv env JL P L j K g fs h hP hL hK
  | .loop ty sts init body, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    cases j <;> simp only [chkB, Bool.false_eq_true] at h
    rename_i init' body' after
    cases hh : loopHead penv env JL.length init body init' <;> simp only [hh, Bool.false_eq_true] at h
    rename_i r
    simp only [Bool.and_eq_true] at h
    obtain ⟨hS, hk⟩ := h
    obtain ⟨hread, hbelow⟩ := loopHead_spec hh
    have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
      have := chkS_sound body penv JL.length init.length r (env ++ stateEnv JL.length init.length) (JL ++ ws)
        P (L ++ xs) (skipJ [] body') [] (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
        (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
        ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
      exact sim_skip (facts_nil _ _) this) ty sts
    exact sim_after out fun y ws' hl hr =>
      hK (env ++ [r]) ws' after y (by rw [List.length_append, hl]; exact hk)
        (localsRel_push (localsRel_append ws' hL) hr)
  | .call fn args, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    simp only [chkB, Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · cases ht : tab.fns fn <;> simp only [ht] at h
      · simp at h
      rename_i t
      cases hr : readRs penv env args <;> simp only [hr] at h
      · simp at h
      rename_i penv'
      simp only [AeneasScalar.evalCalls]
      cases hv : AeneasScalar.evalArguments P L args with
      | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
      | some vs =>
        have F := readRs_sound ctx P JL penv env L hP hL args penv' hr vs hv
        have out := chkLeafB_sound tab calls ctx cal hcal (leafAt_sound tab calls ctx cal hcal hfn 2) g t penv' fs [] JL vs [] _ j (paramsRel_of_forall2 F) hF
          ⟨rfl, fun i v e hv _ => by simp at hv⟩ (afterCall_sound tab ctx hL hK) h
        rcases hfn fn t ht vs with hu | heq
        · simp only [hu, bind_tc_fail]; exact sim_undef _ _ _
        · simp only [heq]; exact out
    cases j <;> simp only [Bool.false_eq_true] at h
    rename_i init' body' after
    cases hr : readRs penv env args <;> simp only [hr, Bool.false_eq_true] at h
    rename_i penv'
    cases hc : cal penv' JL.length fn init' body' <;> simp only [hc, Bool.false_eq_true] at h
    rename_i rk
    obtain ⟨r, k⟩ := rk
    simp only at h
    simp only [AeneasScalar.evalCalls]
    cases hv : AeneasScalar.evalArguments P L args with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some vs =>
      have F := readRs_sound ctx P JL penv env L hP hL args penv' hr vs hv
      have out := hcal penv' JL.length fn init' body' r k hc JL vs rfl (paramsRel_of_forall2 F)
      exact sim_after out fun y ws' hl hr' =>
        hK (env ++ [r]) ws' after y (by rw [List.length_append, hl]; exact h)
          (localsRel_push (localsRel_append ws' hL) hr')
  | .branch c y no, penv, env, JL, P, L, j, K, g, fs, h, hP, hL, hF, hK => by
    cases j <;> try (simp [chkB] at h; done)
    rename_i c' y' n'
    simp only [chkB, Bool.or_eq_true, Bool.and_eq_true] at h
    simp only [AeneasScalar.evalCalls]
    cases hb : AeneasScalar.evalCondition P L c with
    | none => simp only [bind_tc_fail]; exact sim_undef _ _ _
    | some b =>
    rcases h with ⟨⟨hc, hy⟩, hn⟩ | hneg
    · have ev := branch_cond hP hL hc hb
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        refine sim_congr_ev (sim_skip hF (chkB_sound no penv env JL P L _ K g fs hn hP hL hF hK)) ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
      · simp only [ite_true]
        have hF' := facts_branch hP hL hc hb hF
        refine sim_congr_ev (sim_skip hF' (chkB_sound y penv env JL P L _ K g _ hy hP hL hF' hK))
          ⟨0, fun f _ => ?_⟩
        show evalT _ _ _ = _
        rw [evalT_branch_at f c' y' n' ev]; rfl
    · cases c' with
      | atom e' =>
        cases e' with
        | not e =>
          simp only [Bool.and_eq_true] at hneg
          obtain ⟨⟨hc, hy⟩, hn⟩ := hneg
          have ev := branch_cond hP hL hc hb
          have ev' : evalE ctx JL (Cond.atom (.not e)).expr = some (.bool !b) := by
            simp only [Cond.expr] at ev ⊢; simp [evalE, ev]
          cases b
          · simp only [Bool.false_eq_true, ite_false]
            refine sim_congr_ev (sim_skip hF (chkB_sound no penv env JL P L _ K g fs hn hP hL hF hK))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
          · simp only [ite_true]
            have hF' := facts_branch hP hL hc hb hF
            refine sim_congr_ev (sim_skip hF' (chkB_sound y penv env JL P L _ K g _ hy hP hL hF' hK))
              ⟨0, fun f _ => ?_⟩
            show evalT _ _ _ = _
            rw [evalT_branch_at f _ y' n' ev']; rfl
        | _ => simp at hneg
      | _ => simp at hneg
  | .matchEnum .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchEnumResult .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOptionalU32 .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOptionalRecord .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .bind .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .panic, _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by
    cases j <;> simp [chkB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .assertFail, _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by
    cases j <;> simp [chkB] at h
    exact sim_seq (fun y hy => by simp [AeneasScalar.evalCalls] at hy)
      (fun e _ _ => ⟨0, fun f _ => by show evalT _ _ _ = _; rw [evalT.eq_5]⟩)
  | .vectorIndex .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .vectorAppend .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .text .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchOption .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
  | .matchResult .., _, _, _, _, _, j, _, _, _, h, _, _, _, _ => by simp [chkB] at h
end

end

/-! ## Inlined callees -/

theorem calleeAt_sound (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (ctx : Ctx) :
    ∀ d, CalSound ctx tab.lax calls (calleeAt tab d)
  | 0 => fun _ _ _ _ _ _ _ h => by simp [calleeAt] at h
  | d + 1 => by
    intro penv' n f init' body' r k h JL vs hn hP
    simp only [calleeAt] at h
    cases ht : tab.fns f with
    | none => simp [ht] at h
    | some t =>
    cases t <;> simp only [ht] at h <;> try (simp at h; done)
    rename_i ty sts init body
    cases hh : loopHead penv' [] n init body init' <;> simp only [hh] at h
    · simp at h
    rename_i r'
    split at h
    · rename_i hS
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hread, hbelow⟩ := loopHead_spec hh
      subst hn
      have hL : LocalsRel ctx JL [] [] := ⟨rfl, fun i v e hv _ => by simp at hv⟩
      have out := loop_entry (lax := tab.lax) calls hP hread hL (fun xs ws hlen hws => by
        have := chkS_sound tab calls ctx (calleeAt tab d) (calleeAt_sound tab calls hf ctx d) hf body penv'
          JL.length init.length r' ([] ++ stateEnv JL.length init.length) (JL ++ ws) vs ([] ++ xs) (skipJ [] body') []
          (by rw [List.length_append, hws.length_eq, hlen]; exact hS)
          (paramsRel_append ws hP) (by rw [← hlen]; exact localsRel_state hL hws) (facts_nil _ _) JL rfl
          ⟨ws, [], by simp, by rw [hws.length_eq, hlen]⟩ hbelow
        exact sim_skip (facts_nil _ _) this) ty sts
      rcases hf f _ ht vs with hu | heq
      · rw [hu]
        exact ⟨fun y h => by simp at h, fun e h c => by simp at h; exact absurd h.symm c.1⟩
      · rw [heq]; exact out
    · simp at h

/-! ## Exports -/

open AeneasJsCoreRead (Good input tyOf alloc_rel allOk_of)

/-- The parameters of an export, as JavaScript arguments. -/
def params (n : Nat) : List Ent := (List.range n).map (fun i => .scalar (.param i))

/-- A JavaScript value is the same number or Boolean as a scalar Aeneas value. -/
def SameScalar (x : AValue) (p : Value) : Prop :=
  (∀ n, numOf x = some n → p = .num n) ∧ (∀ b, x = .boolean b → p = .bool b)

mutual
/-- A record seen in the heap `h`: an object with the record's field names whose
fields are its fields, objects for record fields and the same number or Boolean
for scalar ones. -/
def RecAt (tab : Tab) (h : Heap) : AValue → Value → Prop
  | .record id vs, w => ∃ a fs, w = .ref a ∧ h[a]? = some (.record fs) ∧
      tab.names id = some (fs.map Prod.fst) ∧ RecsAt tab h fs vs
  | x, p => SameScalar x p
def RecsAt (tab : Tab) (h : Heap) : List (Name × Value) → List AValue → Prop
  | [], [] => True
  | (_, p) :: fs, x :: vs => RecAt tab h x p ∧ RecsAt tab h fs vs
  | _, _ => False
end

theorem recAt_of_enc {tab : Tab} {h : Heap} {ctx : Ctx} {x : AValue} {p : Value} (e : Enc ctx x p) :
    RecAt tab h x p := by
  have s : SameScalar x p := ⟨fun n hn => enc_num e hn, fun b hb => by subst hb; simpa [Enc] using e⟩
  cases x <;> first | (simp [Enc] at e; done) | (simp only [RecAt]; exact s)

theorem recsAt_flat {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {fs : List (Name × Value)} {vs : List AValue}, List.Forall₂ (fun p x => Enc ctx x p.2) fs vs →
      RecsAt tab h fs vs
  | [], [], .nil => trivial
  | (_, _) :: _, _ :: _, .cons e r => ⟨recAt_of_enc e, recsAt_flat r⟩

mutual
theorem recAt_of_rv {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {y : AValue} {rv : RVal} {w : Value}, RVRel tab ctx y rv → RValAt h rv w → RecAt tab h y w
  | y, .val w0, w, e, hw => by
    simp only [RValAt] at hw; subst hw; exact recAt_of_enc e
  | y, .obj fs, w, ⟨id, vs, hy, hn, hr⟩, ⟨a, ws, hw, ha, hws⟩ => by
    subst hy hw
    obtain ⟨hk, hrec⟩ := recsAt_of_rvs hr hws
    simp only [RecAt]
    exact ⟨a, ws, rfl, ha, by rw [hn, hk], hrec⟩
theorem recsAt_of_rvs {tab : Tab} {h : Heap} {ctx : Ctx} :
    ∀ {vs : List AValue} {fs : RVals} {ws : List (Name × Value)}, RVsRel tab ctx vs fs → RValsAt h fs ws →
      rvKeys fs = ws.map Prod.fst ∧ RecsAt tab h ws vs
  | [], .nil, ws, _, hw => by simp only [RValsAt] at hw; subst hw; exact ⟨rfl, trivial⟩
  | v :: vs, .cons k x rest, ws, ⟨e1, e2⟩, ⟨w, ws', hws, a1, a2⟩ => by
    subst hws
    obtain ⟨k2, r2⟩ := recsAt_of_rvs e2 a2
    exact ⟨by simp [rvKeys, k2], recAt_of_rv e1 a1, r2⟩
  | [], .cons .., _, e, _ => by simp [RVsRel] at e
  | _ :: _, .nil, _, e, _ => by simp [RVsRel] at e
end

/-- A payload enum's record seen in the heap `h`: a fresh
`{ $tag: "Variant", field: value, … }` for the variant its tag names, each
field the same number or Boolean as the record slot the variant reads. -/
def PayAt (tab : Tab) (h : Heap) (v : AValue) (w : Value) : Prop :=
  ∃ id vs vw w0, ∃ k : Nat, ∃ nm fl xs a ws, v = .record id vs ∧ tab.views id = some vw ∧
    vs.head? = some w0 ∧ SameScalar w0 (.num k) ∧ vw[k]? = some (nm, fl) ∧ pick vs fl = some xs ∧
    w = .ref a ∧ h[a]? = some (.record (("$tag", .str nm) :: ws)) ∧ ws.map Prod.fst = fl.map Prod.fst ∧
    List.Forall₂ (fun p x => SameScalar x p.2) ws xs

theorem sameScalar_of_enc {ctx : Ctx} {x : AValue} {p : Value} (e : Enc ctx x p) : SameScalar x p :=
  ⟨fun n hn => enc_num e hn, fun b hb => by subst hb; simpa [Enc] using e⟩

theorem sameScalars_of_enc {ctx : Ctx} : ∀ {ws : List (Name × Value)} {xs : List AValue},
    List.Forall₂ (fun p x => Enc ctx x p.2) ws xs → List.Forall₂ (fun p x => SameScalar x p.2) ws xs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons e r => .cons (sameScalar_of_enc e) (sameScalars_of_enc r)

/-- What a JavaScript call returns for an Aeneas value: the same number or
Boolean, a fresh object with the record's field names and values (objects for
record fields), `null` for `None`, `undefined` for `()`, or a fresh
`{ value: x }` for `Some(x)`. -/
def Returns (tab : Tab) (v : AValue) (w : Value) (h : Heap) : Prop :=
  (∀ x, numOf v = some x → w = .num x) ∧ (∀ b, v = .boolean b → w = .bool b) ∧
  (∀ id vs, v = .record id vs → RecAt tab h v w ∨ PayAt tab h v w) ∧
  (v = .optNone → w = .null) ∧ (∀ u, v = .unit u → w = .undef) ∧
  (∀ id x, v = .enumeration id x → w = .num x.val) ∧
  (∀ x, v = .optSome x → ∃ a p, w = .ref a ∧ h[a]? = some (.record [("value", p)]) ∧ SameScalar x p)

theorem enc_bool {ctx : Ctx} {v : AValue} {w : Value} {b : Bool} (he : Enc ctx v w) (hb : v = .boolean b) :
    w = .bool b := by subst hb; simpa [Enc] using he

/-- **Generic export theorem.** If the executor computes a tree that the checker
accepts against an Aeneas tree, then on every argument list of `u32`, Boolean and
byte-slice arguments, calling the export returns what the Aeneas tree returns,
and throws where it fails with a claimed error. -/
theorem export_sound {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkT tab (calleeAt tab d) (params tys.length) [] [] 0 src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys) :
    (∀ v, AeneasScalar.evalCalls calls args [] src = .ok v →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab v w h) ∧
    (∀ e, AeneasScalar.evalCalls calls args [] src = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  subst htys
  obtain ⟨t, hts, he⟩ := AeneasJsCoreScalar.computes hc
  obtain ⟨ws, h', hal, hlen, hr⟩ := alloc_rel args [] good
  let ctx : Ctx := ⟨ws, [] ++ h', 0⟩
  have hP : ParamsRel ctx [] (params (args.map tyOf).length) args := by
    intro i v s hv hs
    simp only [params, List.length_map, List.getElem?_map, List.getElem?_range (List.getElem?_eq_some_iff.mp hv).1,
      Option.map_some, Option.some.injEq] at hs
    subst hs
    obtain ⟨w, hw, e⟩ := hr i v hv
    exact ⟨w, by simp [evalE, ctx, hw], e ctx (fun a x hx => hx)⟩
  have typed : allOk (allocateAll [] (args.map input)).2
      (pad (args.map tyOf).length (allocateAll [] (args.map input)).1) (args.map tyOf) = true := by
    rw [hal]
    simp only [List.length_map]
    rw [← hlen, AeneasJsCoreSound.pad_length]
    exact allOk_of ctx args ws hlen good (fun i v hv => by
      obtain ⟨w, hw, e⟩ := hr i v hv
      exact ⟨w, hw, e ctx (fun a x hx => hx)⟩)
  have S := chkT_sound tab calls ctx (calleeAt tab d) (calleeAt_sound tab calls hf ctx d) hf src _ [] [] args []
    target [] hck hP ⟨rfl, fun i v e hv _ => by simp at hv⟩ (facts_nil _ _)
  have hres : ∀ f, match evalT ⟨ws, [] ++ h', f⟩ [] target with
      | .ok v => ∃ f h, callExport f prog path (exported) (args.map input) = .ok (v, h)
      | .record fs => ∃ f h a, callExport f prog path exported (args.map input) = .ok (.ref a, h) ∧
          h[a]? = some (.record fs)
      | .obj rv => ∃ f h w, callExport f prog path exported (args.map input) = .ok (w, h) ∧
          RValAt h (.obj rv) w
      | .panic => ∃ f, callExport f prog path exported (args.map input) = .error .thrown
      | _ => True := by
    intro f
    have := (symExport_sound hts (args.map input)).1 typed f
    rw [he, hal] at this
    exact this
  refine ⟨fun v hv => ?_, fun e hfail c => ?_⟩
  · obtain ⟨o0, q, f0, hf0⟩ := S.1 v hv
    have hx := hres f0
    have e0 : evalT ⟨ws, [] ++ h', f0⟩ [] target = o0 := hf0 f0 (Nat.le_refl _)
    rw [e0] at hx
    cases o0 <;> simp only [VRel] at q <;> try exact q.elim
    · rename_i w
      obtain ⟨fu, hh, hcall⟩ := hx
      refine ⟨fu, w, hh, hcall, ⟨fun x hx => enc_num q hx, fun b hb => enc_bool q hb, fun id vs hv' => ?_,
        fun hv' => ?_, fun u hv' => ?_, fun id x hv' => ?_, fun x hv' => ?_⟩⟩
      · subst hv'; simp [Enc] at q
      · subst hv'; simp only [Enc] at q; exact q
      · subst hv'; exact q
      · subst hv'; exact q
      · subst hv'; simp [Enc] at q
    · rename_i fs
      obtain ⟨fu, hh, a, hcall, ha⟩ := hx
      rcases q with ⟨id, vs, rfl, hn, hrel⟩ | ⟨x, p, rfl, rfl, e⟩ |
          ⟨id, vs, vw, w0, kk, nm, fl, xs, ws', rfl, hvw, h0, et, hk, hxs, rfl, hkeys, hrel⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => ?_, fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv'⟩⟩
        simp only [AeneasScalar.Value.record.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        left
        simp only [RecAt]
        exact ⟨a, fs, rfl, ha, hn, recsAt_flat hrel⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => by simp at hv', fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x' hv' => ?_⟩⟩
        simp only [AeneasScalar.Value.optSome.injEq] at hv'; subst hv'
        exact ⟨a, p, rfl, ha, fun n hn => enc_num e hn, fun b hb => enc_bool e hb⟩
      · refine ⟨fu, .ref a, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
          fun id' vs' hv' => ?_, fun hv' => by simp at hv', fun u hv' => by simp at hv',
          fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv'⟩⟩
        simp only [AeneasScalar.Value.record.injEq] at hv'
        obtain ⟨rfl, rfl⟩ := hv'
        right
        exact ⟨id, vs, vw, w0, kk, nm, fl, xs, a, ws', rfl, hvw, h0, sameScalar_of_enc et, hk, hxs, rfl, ha,
          hkeys, sameScalars_of_enc hrel⟩
    · rename_i rv
      obtain ⟨fu, hh, w, hcall, hw⟩ := hx
      have hy := recAt_of_rv q hw
      obtain ⟨id, vs, rfl, hn, hr⟩ := q
      refine ⟨fu, w, hh, hcall, ⟨fun x hx => by simp [numOf] at hx, fun b hb => by simp at hb,
        fun id' vs' hv' => .inl hy, fun hv' => by simp at hv', fun u hv' => by simp at hv',
        fun _ _ hv' => by simp at hv', fun x hv' => by simp at hv'⟩⟩
  · obtain ⟨f0, hf0⟩ := S.2 e hfail c
    have hx := hres f0
    rw [show evalT ⟨ws, [] ++ h', f0⟩ [] target = .panic from hf0 f0 (Nat.le_refl _)] at hx
    exact hx

/-! ## Single-function units -/

/-- The resolver of a unit with no calls. -/
def noCalls : AeneasScalar.CallResolver := fun _ _ => .fail .undef

mutual
theorem evalWith_eq (P : List AValue) : ∀ (L : List AValue) (t : AeneasScalar.Tree),
    AeneasScalar.evalWith P L t = AeneasScalar.evalCalls noCalls P L t
  | L, .ret _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .add _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .sub _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .branch _ y n => by
    (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L y, evalWith_eq P L n]) <;> rfl
  | L, .matchEnum _ _ arms => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalEnumArms_eq P L arms]
  | L, .matchEnumResult _ _ _ ok err => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ ok
    · funext x; exact evalWith_eq P _ err
  | L, .matchOptionalU32 _ present absent => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ present
    · funext x; exact evalWith_eq P _ absent
  | L, .matchOptionalRecord _ _ _ present absent => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    congr 1
    · funext x; exact evalWith_eq P _ present
    · funext x; exact evalWith_eq P _ absent
  | L, .bind _ v b => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L v]
    refine congrArg₂ _ (by rfl) (funext fun y => ?_)
    exact evalWith_eq P _ b
  | L, .panic => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .assertFail => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .call _ _ => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    split <;> rfl
  | L, .byteSliceGet _ _ => by (simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]) <;> rfl
  | L, .vectorIndex _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .vectorAppend _ _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .text _ _ => by simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
  | L, .loop _ _ init body => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    generalize AeneasScalar.evalArguments P L init = o
    cases o with
    | none => rfl
    | some vs =>
      show loop _ vs = loop _ vs
      congr 1; funext st; exact evalStepWith_eq P _ body
  | L, .matchOption subj no yes => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls, evalWith_eq P L no]
    generalize AeneasScalar.evalExpr P L subj = o
    cases o with
    | none => rfl
    | some v => cases v <;> first | rfl | exact evalWith_eq P _ yes
  | L, .matchResult subj ok err => by
    simp only [AeneasScalar.evalWith, AeneasScalar.evalCalls]
    generalize AeneasScalar.evalExpr P L subj = o
    cases o with
    | none => rfl
    | some v => cases v <;> first | rfl | exact evalWith_eq P _ ok | exact evalWith_eq P _ err

theorem evalStepWith_eq (P : List AValue) : ∀ (L : List AValue) (s : AeneasScalar.LoopStep),
    AeneasScalar.evalStepWith P L s = AeneasScalar.evalStepCalls noCalls P L s
  | L, .cont _ => by (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]) <;> rfl
  | L, .done _ => by (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]) <;> rfl
  | L, .branch _ y n => by
    (simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls, evalStepWith_eq P L y,
      evalStepWith_eq P L n]) <;> rfl
  | L, .matchOptionalRecord _ _ _ present absent => by
    simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]
    congr 1
    · funext x; exact evalStepWith_eq P _ present
    · funext x; exact evalStepWith_eq P _ absent
  | L, .bind _ v b => by
    simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls, evalWith_eq P L v]
    refine congrArg₂ _ (by rfl) (funext fun y => ?_)
    exact evalStepWith_eq P _ b
  | L, .panic => by simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]
  | L, .assertFail => by simp only [AeneasScalar.evalStepWith, AeneasScalar.evalStepCalls]

theorem evalEnumArms_eq (P : List AValue) : ∀ (L : List AValue) (arms : List (Nat × AeneasScalar.Tree)),
    AeneasScalar.evalEnumArmsWith P L arms = AeneasScalar.evalEnumArmsCalls noCalls P L arms
  | L, [] => by simp only [AeneasScalar.evalEnumArmsWith, AeneasScalar.evalEnumArmsCalls]
  | L, (tag, arm) :: rest => by
    simp only [AeneasScalar.evalEnumArmsWith, AeneasScalar.evalEnumArmsCalls, evalEnumArms_eq P L rest,
      evalWith_eq P L arm]
end

theorem noCalls_ok (tab : Tab) (h : ∀ f, tab.fns f = none) : FnsOk tab noCalls :=
  fun f t ht => by rw [h f] at ht; cases ht

/-! ## Agreement with the Rust function -/

/-- With the unit's `source_eq` (the tree computes the Aeneas model of the Rust
function), the export agrees with the Rust function. -/
theorem export_agrees {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (calls : AeneasScalar.CallResolver) (hf : FnsOk tab calls) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkT tab (calleeAt tab d) (params tys.length) [] [] 0 src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.evalCalls calls args [] src = (do return enc (← model))) :
    (∀ r, model = .ok r →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
    (∀ e, model = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) := by
  obtain ⟨hok, hfail⟩ := export_sound hc tab calls hf d hck args good htys
  exact ⟨fun r hr => hok _ (by rw [source, hr]; simp [Functor.map]),
    fun e he c => hfail e (by rw [source, he]; simp [Functor.map]) c⟩

/-- The same for a unit with one function and no calls (`source_eq` about `eval`). -/
theorem export_agrees_single {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {target : Tree} (hc : (symExport k prog path exported tys).map Tree.canon = some target.canon)
    (tab : Tab) (hnone : ∀ f, tab.fns f = none) (d : Nat)
    {src : AeneasScalar.Tree} (hck : chkT tab (calleeAt tab d) (params tys.length) [] [] 0 src target = true)
    (args : List AValue) (good : ∀ v ∈ args, Good v) (htys : args.map tyOf = tys)
    {β : Type} (enc : β → AValue) {model : Result β}
    (source : AeneasScalar.eval src args = (do return enc (← model))) :
    (∀ r, model = .ok r →
      ∃ fuel w h, callExport fuel prog path exported (args.map input) = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
    (∀ e, model = .fail e → Claim tab.lax e →
      ∃ fuel, callExport fuel prog path exported (args.map input) = .error .thrown) :=
  export_agrees hc tab noCalls (noCalls_ok tab hnone) d hck args good htys enc
    (by rw [← evalWith_eq]; exact source)

/-- `b`, hidden from the elaborator. Certificates claim `kernelOnly (chkT ..) = true`
by `decide +kernel`: the kernel unfolds it as usual, but when the claim is false the
elaborator's `whnf`, which rewords the error, stops here instead of re-running the
whole checker (which can exhaust memory). -/
@[irreducible] def kernelOnly (b : Bool) : Bool := b

theorem of_kernelOnly {b : Bool} (h : kernelOnly b = true) : b = true := by
  unfold kernelOnly at h; exact h

end AeneasJsCoreCheck
