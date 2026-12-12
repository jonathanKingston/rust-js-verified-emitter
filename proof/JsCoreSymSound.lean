import JsCoreSym
import JsCoreMono

/-!
# Soundness of the symbolic executor

`symExport_sound`: whenever `symExport` computes a tree for an export,
calling that export under the `JsCore` semantics with any arguments either
throws, when some argument is not of its parameter type, or behaves exactly as
the tree: it returns the tree's value, or throws where the tree panics. The
proof is once for every program and is independent of any particular module.

Fuel: JsCore's interpreter takes a fuel bound. The theorems here say that
*some* fuel gives the answer; `JsCoreMono.lean` shows every larger fuel gives
the same one.
-/
/-! ## Facts about scalar values and calls -/

namespace JsCore.Scalar
set_option linter.unusedSimpArgs false
open JsCore

theorem eq_some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

theorem evalE_append (params locals more : List Value) :
    ∀ (s : SExpr) (v : Value), evalE params locals s = some v → evalE params (locals ++ more) s = some v := by
  intro s
  induction s with
  | param i => intro v h; simpa [evalE] using h
  | «local» i =>
    intro v h
    simp only [evalE] at h ⊢
    have hi : i < locals.length := by
      rcases Nat.lt_or_ge i locals.length with hi | hi
      · exact hi
      · rw [List.getElem?_eq_none hi] at h; cases h
    rw [List.getElem?_append_left hi]; exact h
  | lit n => intro v h; simpa [evalE] using h
  | boolean b => intro v h; simpa [evalE] using h
  | less a b iha ihb | greater a b iha ihb | lessEq a b iha ihb | greaterEq a b iha ihb
  | equal a b iha ihb | different a b iha ihb =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha, compareNum, equalValues] at h
    | some va =>
      cases hb : evalE params locals b with
      | none => cases va <;> simp [ha, hb, compareNum, equalValues] at h
      | some vb => rw [iha va ha, ihb vb hb]; rw [ha, hb] at h; exact h
  | «not» a iha =>
    intro v h
    simp only [evalE] at h ⊢
    cases ha : evalE params locals a with
    | none => simp [ha] at h
    | some va => rw [iha va ha]; rw [ha] at h; exact h

theorem hasTy_u32 {v : Value} (h : hasTy v .u32) : ∃ n, v = .num n ∧ 0 ≤ n ∧ n ≤ u32Max := by
  cases v <;> simp_all [hasTy]

theorem hasTy_bool {v : Value} (h : hasTy v .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [hasTy]

theorem resolve_local {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m)
    {g : Name} {fn : Function} (hg : m.function? g = some fn) (k : Nat) :
    resolve prog (k + 1) path g = some (path, fn) := by
  simp [resolve, hm, hg, bind, Option.bind]

def okTy : Value → Ty → Bool
  | .num n, .u32 => decide (0 ≤ n ∧ n ≤ u32Max)
  | .bool _, .bool => true
  | _, _ => false

theorem okTy_iff (v : Value) (t : Ty) : okTy v t = true ↔ hasTy v t := by
  cases v <;> cases t <;> simp [okTy, hasTy]

def Lookups (ls : Locals) : List Name → List Value → Prop
  | [], [] => True
  | p :: ps, w :: ws => lookup ls p = .ok w ∧ Lookups ls ps ws
  | _, _ => False

def allOk : List Value → List Ty → Bool
  | [], [] => true
  | w :: ws, t :: ts => okTy w t && allOk ws ts
  | _, _ => false

/-- The arguments a function with `n` parameters sees: missing ones are `undefined`. -/
def pad : Nat → List Value → List Value
  | 0, _ => []
  | n + 1, [] => .undef :: pad n []
  | n + 1, v :: vs => v :: pad n vs

theorem lookups_cons {ls : Locals} {b : Binding} :
    ∀ {ps : List Name} {ws : List Value}, (∀ q ∈ ps, b.name ≠ q) → Lookups ls ps ws → Lookups (b :: ls) ps ws
  | [], [], _, _ => trivial
  | q :: qs, w :: ws, hn, ⟨hq, hr⟩ => by
    have hb : (b.name == q) = false := by simpa using hn q (by simp)
    exact ⟨by simpa [lookup, List.find?, hb] using hq,
      lookups_cons (fun q' hq' => hn q' (by simp [hq'])) hr⟩
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

theorem lookups_bindParams : ∀ (ps : List Name) (vs : List Value), distinct ps = true →
    Lookups (bindParams ps vs) ps (pad ps.length vs)
  | [], _, _ => trivial
  | p :: ps, vs, hd => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true'] at hd
    obtain ⟨hp, hd⟩ := hd
    have hn : ∀ q ∈ ps, p ≠ q := fun q hq e => by subst e; simp [hq] at hp
    cases vs with
    | nil =>
      exact ⟨by simp [bindParams, lookup, List.find?], lookups_cons hn (lookups_bindParams ps [] hd)⟩
    | cons v vs =>
      exact ⟨by simp [bindParams, lookup, List.find?], lookups_cons hn (lookups_bindParams ps vs hd)⟩

end JsCore.Scalar

namespace JsCore.Sym
open JsCore JsCore.Scalar
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ## Lists related pointwise -/

inductive L2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : L2 R [] []
  | cons {a b as bs} : R a b → L2 R as bs → L2 R (a :: as) (b :: bs)

theorem L2.imp {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : L2 R as bs → L2 S as bs := by
  intro hl
  induction hl with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

theorem L2.length {R : α → β → Prop} : L2 R as bs → as.length = bs.length := by
  intro hl
  induction hl with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem L2.append {R : α → β → Prop} : L2 R as bs → L2 R cs ds → L2 R (as ++ cs) (bs ++ ds) := by
  intro h1 h2
  induction h1 with
  | nil => exact h2
  | cons hr _ ih => exact .cons hr ih

theorem L2.take {R : α → β → Prop} : L2 R as bs → ∀ n, L2 R (as.take n) (bs.take n) := by
  intro hl
  induction hl with
  | nil => intro n; simpa using L2.nil
  | cons hr _ ih => intro n; cases n with
    | zero => exact .nil
    | succ n => exact .cons hr (ih n)

/-! ## What symbolic values denote -/

section
variable (ps : List Value) (base : Nat)

def SVal.Den (lv : List Value) : SVal → Value → Prop
  | .scalar s t, v => evalE ps lv s = some v ∧ hasTy v t
  | .undef, v => v = .undef
  | .ref a, v => v = .ref (base + a)

def SlotDen (lv : List Value) (s : Slot) (b : Binding) : Prop :=
  s.name = b.name ∧ s.constant = b.constant ∧ SVal.Den ps base lv s.value b.value

def EnvDen (lv : List Value) : SEnv → Locals → Prop := L2 (SlotDen ps base lv)

def FieldDen (lv : List Value) (a : Name × SVal) (b : Name × Value) : Prop :=
  a.1 = b.1 ∧ SVal.Den ps base lv a.2 b.2

def FieldsDen (lv : List Value) : SRecord → List (Name × Value) → Prop := L2 (FieldDen ps base lv)

/-- The concrete heap is `base` objects the code never sees, followed by
objects matching the symbolic heap. -/
def HeapDen (lv : List Value) (sh : SHeap) (h : Heap) : Prop :=
  h.length = base + sh.length ∧
  ∀ a r, sh[a]? = some r →
    ∃ fs, h[base + a]? = some (r.kind.make fs) ∧ FieldsDen ps base lv r.fields fs

def Corr (lv : List Value) (st : St) (ls : Locals) (h : Heap) : Prop :=
  EnvDen ps base lv st.env ls ∧ HeapDen ps base lv st.heap h ∧ lv.length = st.n

end

/-! ## Running a symbolic tree -/

inductive Res (α : Type) where
  | ok (a : α) (lv : List Value)
  | panic
  | stuck

def STree.run {α : Type} (ps : List Value) : List Value → STree α → Res α
  | lv, .leaf a => .ok a lv
  | _, .panic => .panic
  | lv, .branch c y n => match evalE ps lv c with
    | some (.bool true) => y.run ps lv
    | some (.bool false) => n.run ps lv
    | _ => .stuck
  | lv, .bind op a b t => match checked op (evalE ps lv a) (evalE ps lv b) with
    | .ok v => t.run ps (lv ++ [v])
    | .panic => .panic
    | .stuck => .stuck

theorem run_ext {α : Type} (ps : List Value) :
    ∀ (t : STree α) (lv lv' : List Value) (a : α), t.run ps lv = .ok a lv' → ∃ more, lv' = lv ++ more := by
  intro t
  induction t with
  | leaf a => intro lv lv' a' h; simp only [STree.run, Res.ok.injEq] at h; exact ⟨[], by simp [h.2]⟩
  | panic => intro lv lv' a h; simp [STree.run] at h
  | branch c y n ihy ihn =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · exact ihy _ _ _ h
    · exact ihn _ _ _ h
    · cases h
  | bind op x y t ih =>
    intro lv lv' a h
    simp only [STree.run] at h
    split at h
    · rename_i v _
      obtain ⟨more, rfl⟩ := ih _ _ _ h
      exact ⟨v :: more, by simp⟩
    · cases h
    · cases h

theorem run_graft {α β : Type} (ps : List Value) {k : α → Option (STree β)} :
    ∀ (t : STree α) (T : STree β), t.graft k = some T → ∀ lv,
      match t.run ps lv with
      | .ok a lv' => ∃ t', k a = some t' ∧ T.run ps lv = t'.run ps lv'
      | .panic => T.run ps lv = .panic
      | .stuck => T.run ps lv = .stuck := by
  intro t
  induction t with
  | leaf a => intro T h lv; exact ⟨T, h, rfl⟩
  | panic => intro T h lv; simp only [STree.graft, Option.some.injEq] at h; subst h; rfl
  | branch c y n ihy ihn =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases hy : y.graft k with
    | none => simp [hy] at h
    | some Y =>
      cases hn : n.graft k with
      | none => simp [hy, hn] at h
      | some N =>
        simp only [hy, hn, pure, Option.some.injEq] at h
        subst h
        simp only [STree.run]
        have hY := ihy Y hy lv
        have hN := ihn N hn lv
        generalize evalE ps lv c = e
        rcases e with _ | (_ | (_ | _) | _ | _ | _ | _) <;> first | exact hY | exact hN | rfl
  | bind op x y t ih =>
    intro T h lv
    simp only [STree.graft, bind, Option.bind] at h
    cases ht : t.graft k with
    | none => simp [ht] at h
    | some T' =>
      simp only [ht, pure, Option.some.injEq] at h
      subst h
      simp only [STree.run]
      generalize checked op (evalE ps lv x) (evalE ps lv y) = o
      rcases o with v | _ | _
      · exact ih T' ht _
      · rfl
      · rfl

/-- `C` (some fuel of it) does what the tree says, for every outcome. -/
def Sim {α β : Type} (ps : List Value) (lv : List Value) (T : STree α) (G : α → List Value → β → Prop)
    (C : Nat → Except Fault β) : Prop :=
  match T.run ps lv with
  | .ok a lv' => ∃ f b, C f = .ok b ∧ G a lv' b
  | .panic => ∃ f, C f = .error .thrown
  | .stuck => True

theorem graft_sim {α β γ δ : Type} {ps lv : List Value} {t : STree α} {k : α → Option (STree β)}
    {T : STree β} (hg : t.graft k = some T)
    {C1 : Nat → Except Fault γ} {C : Nat → Except Fault δ} {G1 : α → List Value → γ → Prop}
    {G : β → List Value → δ → Prop} {D : γ → Nat → Except Fault δ}
    (h1 : Sim ps lv t G1 C1)
    (hk : ∀ a lv' c t', G1 a lv' c → t.run ps lv = .ok a lv' → k a = some t' → Sim ps lv' t' G (D c))
    (hseq : ∀ a lv' c t' f f' r, G1 a lv' c → t.run ps lv = .ok a lv' → k a = some t' →
      C1 f = .ok c → D c f' = r → r ≠ .error .fuel → ∃ F, C F = r)
    (hthrow : ∀ f, C1 f = .error .thrown → ∃ F, C F = .error .thrown) :
    Sim ps lv T G C := by
  have hr := run_graft ps t T hg lv
  unfold Sim at h1 ⊢
  revert h1 hr
  cases hrun : t.run ps lv with
  | ok a lv' =>
    intro h1 hr
    obtain ⟨t', hk', hT⟩ := hr
    obtain ⟨f, c, hc, hG⟩ := h1
    have hs := hk a lv' c t' hG hrun hk'
    unfold Sim at hs
    rw [hT]
    revert hs
    cases t'.run ps lv' with
    | ok b lv'' =>
      intro ⟨f', d, hd, hG'⟩
      obtain ⟨F, hF⟩ := hseq a lv' c t' f f' _ hG hrun hk' hc hd (by simp)
      exact ⟨F, d, hF, hG'⟩
    | panic =>
      intro ⟨f', hd⟩
      exact hseq a lv' c t' f f' _ hG hrun hk' hc hd (by simp)
    | stuck => intro _; trivial
  | panic =>
    intro ⟨f, hf⟩ hr
    rw [hr]
    exact hthrow f hf
  | stuck => intro _ hr; rw [hr]; trivial

theorem sim_leaf {α β : Type} {ps lv : List Value} {a : α} {G : α → List Value → β → Prop}
    {C : Nat → Except Fault β} : Sim ps lv (.leaf a) G C ↔ ∃ f b, C f = .ok b ∧ G a lv b := Iff.rfl

/-- Change the concrete computation and the relation of a simulation. -/
theorem sim_post {α β γ : Type} {ps lv : List Value} {T : STree α} {G : α → List Value → β → Prop}
    {G' : α → List Value → γ → Prop} {C : Nat → Except Fault β} {C' : Nat → Except Fault γ}
    (hs : Sim ps lv T G C)
    (hok : ∀ f a lv' b, T.run ps lv = .ok a lv' → C f = .ok b → G a lv' b → ∃ F b', C' F = .ok b' ∧ G' a lv' b')
    (hthrow : ∀ f, C f = .error .thrown → ∃ F, C' F = .error .thrown) : Sim ps lv T G' C' := by
  unfold Sim at hs ⊢
  revert hs
  cases hr : T.run ps lv with
  | ok a lv' => intro ⟨f, b, h1, h2⟩; exact hok f a lv' b hr h1 h2
  | panic => intro ⟨f, h⟩; exact hthrow f h
  | stuck => intro _; trivial

/-! ## Recognised helpers behave as their shapes say -/

theorem ok_ne_fuel {α : Type} {a : α} : (Except.ok a : Except Fault α) ≠ .error .fuel := by simp

theorem thrown_ne_fuel {α : Type} : (Except.error .thrown : Except Fault α) ≠ .error .fuel := by simp


theorem isThrow_cases {t : Stmt} (h : isThrow t = true) :
    ∃ c m, t = .throw (.newError c [.lit (.str m)]) ∨ t = .block [.throw (.newError c [.lit (.str m)])] := by
  unfold isThrow at h
  split at h
  · exact ⟨_, _, Or.inl rfl⟩
  · exact ⟨_, _, Or.inr rfl⟩
  · cases h

theorem isEmptyElse_cases {o : Option Stmt} (h : isEmptyElse o = true) : o = none ∨ o = some (.block []) := by
  unfold isEmptyElse at h
  split at h
  · exact Or.inl rfl
  · exact Or.inr rfl
  · cases h

theorem throw_exec {p : Program} {path : String} {t : Stmt} (ht : isThrow t = true) (ls : Locals) (h : Heap) :
    execStmt 10 p path ls h t = .error .thrown := by
  obtain ⟨c, m, rfl | rfl⟩ := isThrow_cases ht <;>
    simp [execStmt, execList, evalExpr, evalList, Lit.value, bind, Except.bind, pure, Except.pure]

def helperBody (l r s : Name) (yes : Stmt) (no : Option Stmt) : Op → List Stmt
  | .add => [.decl true [(s, some (.bin .add (.var l) (.var r)))],
      .branch (.bin .gt (.var s) (.lit (.num 4294967295))) yes no, .ret (some (.var s))]
  | .sub => [.decl true [(s, some (.bin .sub (.var l) (.var r)))],
      .branch (.bin .lt (.var s) (.lit (.num 0))) yes no, .ret (some (.var s))]

theorem helper?_spec {fn : Function} {op : Op} (h : helper? fn = some op) :
    ∃ l r s yes no, fn.params = [l, r] ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r ∧ isThrow yes = true ∧ isEmptyElse no = true ∧
      fn.body = helperBody l r s yes no op := by
  unfold helper? at h
  split at h
  · rename_i l r s bop l' r' cop s1 bound yes no s2 hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, rfl, hlr, hsl, hsr, hy, hn⟩ := hc
      split at h
      · rename_i hk
        obtain ⟨rfl, rfl, rfl⟩ := hk
        cases h
        exact ⟨_, _, _, _, _, hp, hlr, hsl, hsr, hy, hn, hb⟩
      · split at h
        · rename_i hk
          obtain ⟨rfl, rfl, rfl⟩ := hk
          cases h
          exact ⟨_, _, _, _, _, hp, hlr, hsl, hsr, hy, hn, hb⟩
        · cases h
    · cases h
  · cases h

/-- The concrete call a checked-helper `bind` stands for. -/
theorem helper_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {op : Op} (hh : helper? fn = some op)
    {x y : Int} (hx : 0 ≤ x ∧ x ≤ u32Max) (hy : 0 ≤ y ∧ y ≤ u32Max) (h : Heap) :
    callFunction 30 p path g [.num x, .num y] h =
      if 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max then .ok (.num (op.apply x y), h) else .error .thrown := by
  obtain ⟨l, r, s, yes, no, hp, hlr, hsl, hsr, hy', hn, hb⟩ := helper?_spec hh
  have hrl : (r == l) = false := by simpa using Ne.symm hlr
  have hlr' : (l == r) = false := by simpa using hlr
  have hsl' : (s == l) = false := by simpa using hsl
  have hsr' : (s == r) = false := by simpa using hsr
  have hls : (l == s) = false := by simpa using Ne.symm hsl
  have hrs : (r == s) = false := by simpa using Ne.symm hsr
  have hm : u32Max = 4294967295 := rfl
  have hex : ∀ z : Int, -4294967296 ≤ z → z ≤ 8589934590 → exact z = .ok (.num z) := by
    intro z h1 h2; unfold exact; split
    · rfl
    · exfalso; unfold exactLimit at *; omega
  have ht : ∀ ls f, 10 ≤ f → execStmt f p path' ls h yes = .error .thrown :=
    fun ls f hf => execStmt_lift (throw_exec hy' ls h) thrown_ne_fuel hf
  have hz := hex (op.apply x y) (by cases op <;> simp [Op.apply] <;> omega) (by cases op <;> simp [Op.apply] <;> omega)
  simp only [callFunction.eq_2, hr, hp, hb, bindParams]
  by_cases hok : 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max
  · simp only [hok, and_self, ↓reduceIte]
    have hc : (op = .add → ¬ (x + y > 4294967295)) ∧ (op = .sub → ¬ (x - y < 0)) := by
      constructor <;> intro e <;> subst e <;> simp [Op.apply] at hok <;> omega
    rcases isEmptyElse_cases hn with rfl | rfl <;>
    cases op <;> simp only [Op.apply] at hz hc ⊢ <;>
    simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
      execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
      hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
      List.cons_append, List.nil_append, ↓reduceIte, List.take, hc]
  · simp only [hok, ↓reduceIte]
    have hc : (op = .add → x + y > 4294967295) ∧ (op = .sub → x - y < 0) := by
      constructor <;> intro e <;> subst e <;> simp [Op.apply] at hok <;> omega
    rcases isEmptyElse_cases hn with rfl | rfl <;>
    cases op <;> simp only [Op.apply] at hz hc ⊢ <;>
    simp [helperBody, execList.eq_3, execList.eq_2, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7, execStmt.eq_13,
      execDecl.eq_3, execDecl.eq_2, evalExpr.eq_16, evalExpr.eq_6, evalExpr.eq_2, lookup, List.find?, List.any,
      hrl, hlr', hsl', hsr', hls, hrs, beq_self_eq_true, binary, hz, Lit.value, bind, Except.bind, pure, Except.pure,
      List.cons_append, List.nil_append, ↓reduceIte, List.take, hc, ht]

def u32Nested (v : Name) (t1 t2 t3 : Stmt) : List Stmt :=
  [.branch (.isInteger (.var v))
    (.block [.branch (.bin .lt (.var v) (.lit (.num 0))) t1 none,
             .branch (.bin .gt (.var v) (.lit (.num 4294967295))) t2 none]) (some t3)]

def u32Or (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.or (.or (.not (.isInteger (.var v))) (.bin .lt (.var v) (.lit (.num 0))))
    (.bin .gt (.var v) (.lit (.num 4294967295)))) t none]

def boolCheck (v : Name) (t : Stmt) : List Stmt :=
  [.branch (.bin .strictNe (.typeOf (.var v)) (.lit (.str "boolean"))) t none]

theorem guardTy?_spec {fn : Function} {t : Ty} (h : guardTy? fn = some t) :
    ∃ v, fn.params = [v] ∧
      ((t = .u32 ∧ ∃ t1 t2 t3, isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true ∧
          fn.body = u32Nested v t1 t2 t3) ∨
       (t = .u32 ∧ ∃ t1, isThrow t1 = true ∧ fn.body = u32Or v t1) ∨
       (t = .bool ∧ ∃ t1, isThrow t1 = true ∧ fn.body = boolCheck v t1)) := by
  unfold guardTy? at h
  split at h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, h1, h2, h3⟩ := hc
      cases h
      exact ⟨_, hp, Or.inl ⟨rfl, _, _, _, h1, h2, h3, hb⟩⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inl ⟨rfl, _, h1, hb⟩)⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, h1⟩ := hc
      cases h
      exact ⟨_, hp, Or.inr (Or.inr ⟨rfl, _, h1, hb⟩)⟩
    · cases h
  · cases h

theorem guard_call {p : Program} {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) {t : Ty} (hg : guardTy? fn = some t)
    (w : Value) (h : Heap) :
    callFunction 30 p path g [w] h = if okTy w t then .ok (.undef, h) else .error .thrown := by
  obtain ⟨v, hp, hs⟩ := guardTy?_spec hg
  have ht : ∀ t1 : Stmt, isThrow t1 = true → ∀ ls f, 10 ≤ f → execStmt f p path' ls h t1 = .error .thrown :=
    fun t1 h1 ls f hf => execStmt_lift (throw_exec h1 ls h) thrown_ne_fuel hf
  simp only [callFunction.eq_2, hr, hp, bindParams]
  rcases hs with ⟨rfl, t1, t2, t3, h1, h2, h3, hb⟩ | ⟨rfl, t1, h1, hb⟩ | ⟨rfl, t1, h1, hb⟩ <;>
    simp only [hb, u32Nested, u32Or, boolCheck]
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, ht t2 h2, bind, Except.bind, pure, Except.pure]
        · have : okTy (.num n) .u32 = true := (okTy_iff _ _).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure, List.take]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        ht t3 h3, bind, Except.bind, pure, Except.pure]
  · cases w with
    | num n =>
      by_cases n1 : n < 0
      · have : okTy (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _).1 e; simp only [hasTy, u32Max] at this; omega
        simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
          binary, Lit.value, n1, ht t1 h1, bind, Except.bind, pure, Except.pure]
      · by_cases n2 : n > 4294967295
        · have : okTy (.num n) .u32 = false := Bool.eq_false_iff.mpr fun e => by have := (okTy_iff _ _).1 e; simp only [hasTy, u32Max] at this; omega
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, ht t1 h1, bind, Except.bind, pure, Except.pure]
        · have : okTy (.num n) .u32 = true := (okTy_iff _ _).2 (by simp only [hasTy, u32Max]; omega)
          simp [this, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
            binary, Lit.value, n1, n2, bind, Except.bind, pure, Except.pure]
    | _ =>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        ht t1 h1, bind, Except.bind, pure, Except.pure]
  · cases w <;>
      simp [okTy, execList.eq_3, execList.eq_2, execStmt.eq_6, execStmt.eq_7, evalExpr, lookup, List.find?,
        binary, typeName, Lit.value, ht t1 h1, bind, Except.bind, pure, Except.pure]

theorem sim_congr {α β : Type} {ps lv : List Value} {T T' : STree α} {G : α → List Value → β → Prop}
    {C : Nat → Except Fault β} (he : T'.run ps lv = T.run ps lv) (hs : Sim ps lv T G C) : Sim ps lv T' G C := by
  unfold Sim at hs ⊢; rw [he]; exact hs

/-! ## Denotations survive new locals -/

section
variable {ps : List Value} {base : Nat}

theorem den_append {lv : List Value} (more : List Value) :
    ∀ {v : SVal} {w : Value}, SVal.Den ps base lv v w → SVal.Den ps base (lv ++ more) v w
  | .scalar s t, w, ⟨he, ht⟩ => ⟨evalE_append ps lv more s w he, ht⟩
  | .undef, _, h => h
  | .ref _, _, h => h

theorem envDen_append {lv : List Value} (more : List Value) {env : SEnv} {ls : Locals}
    (h : EnvDen ps base lv env ls) : EnvDen ps base (lv ++ more) env ls :=
  L2.imp (fun _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, den_append more h3⟩) h

theorem fieldsDen_append {lv : List Value} (more : List Value) {r : SRecord} {fs : List (Name × Value)}
    (h : FieldsDen ps base lv r fs) : FieldsDen ps base (lv ++ more) r fs :=
  L2.imp (fun _ _ ⟨h1, h2⟩ => ⟨h1, den_append more h2⟩) h

theorem heapDen_append {lv : List Value} (more : List Value) {sh : SHeap} {h : Heap}
    (hh : HeapDen ps base lv sh h) : HeapDen ps base (lv ++ more) sh h :=
  ⟨hh.1, fun a r hr => let ⟨fs, h1, h2⟩ := hh.2 a r hr; ⟨fs, h1, fieldsDen_append more h2⟩⟩

theorem den_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {v : SVal} {w : Value}
    (h : SVal.Den ps base lv v w) : SVal.Den ps base lv' v w := by
  obtain ⟨more, rfl⟩ := ext; exact den_append more h

theorem envDen_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {env : SEnv} {ls : Locals}
    (h : EnvDen ps base lv env ls) : EnvDen ps base lv' env ls := by
  obtain ⟨more, rfl⟩ := ext; exact envDen_append more h

theorem heapDen_ext {lv lv' : List Value} (ext : ∃ more, lv' = lv ++ more) {sh : SHeap} {h : Heap}
    (hh : HeapDen ps base lv sh h) : HeapDen ps base lv' sh h := by
  obtain ⟨more, rfl⟩ := ext; exact heapDen_append more hh

/-! ## Locals -/

theorem lookupS_sound {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    {x : Name} {v : SVal} (hl : lookupS env x = some v) :
    ∃ w, lookup ls x = .ok w ∧ SVal.Den ps base lv v w := by
  induction he with
  | nil => simp [lookupS] at hl
  | @cons s b env ls hsb _ ih =>
    obtain ⟨hn, hc, hv⟩ := hsb
    by_cases hx : (s.name == x) = true
    · have hb : (b.name == x) = true := by rw [← hn]; exact hx
      simp only [lookupS, List.find?, hx, Option.map_some, Option.some.injEq] at hl
      subst hl
      exact ⟨b.value, by simp [lookup, List.find?, hb], hv⟩
    · have hb : (b.name == x) = false := by rw [← hn]; simpa using hx
      have hx' : (s.name == x) = false := by simpa using hx
      simp only [lookupS, List.find?, hx'] at hl
      obtain ⟨w, h1, h2⟩ := ih hl
      exact ⟨w, by simpa [lookup, List.find?, hb] using h1, h2⟩

theorem any_den {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls) (x : Name) :
    env.any (·.name == x) = ls.any (·.name == x) := by
  induction he with
  | nil => rfl
  | cons hsb _ ih => simp only [List.any_cons, ih, hsb.1]

theorem storeS_sound {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    {x : Name} {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) {env' : SEnv}
    (hs : storeS env x v = some env') : ∃ ls', store ls x w = .ok ls' ∧ EnvDen ps base lv env' ls' := by
  induction he generalizing env' with
  | nil => simp [storeS] at hs
  | @cons s b env ls hsb _ ih =>
    obtain ⟨hn, hc, hv'⟩ := hsb
    by_cases hx : (s.name == x) = true
    · have hb : (b.name == x) = true := by rw [← hn]; exact hx
      simp only [storeS, hx, ↓reduceIte] at hs
      by_cases hk : s.constant = true
      · simp [hk] at hs
      · have hk' : b.constant = false := by rw [← hc]; simpa using hk
        rw [if_neg hk, Option.some.injEq] at hs
        subst hs
        refine ⟨{ b with value := w } :: ls, ?_, .cons ⟨hn, hc, hv⟩ (by assumption)⟩
        simp only [store, hb, hk', ↓reduceIte]; rfl
    · have hb : (b.name == x) = false := by rw [← hn]; simpa using hx
      have hx' : (s.name == x) = false := by simpa using hx
      simp only [storeS, hx', Bool.false_eq_true, ↓reduceIte] at hs
      cases hr : storeS env x v with
      | none => simp [hr] at hs
      | some env'' =>
        simp only [hr, Option.map_eq_map, Option.map_some, Option.some.injEq] at hs
        subst hs
        obtain ⟨ls', h1, h2⟩ := ih hr
        exact ⟨b :: ls', by simp [store, hb, h1, bind, Except.bind, pure, Except.pure], .cons ⟨hn, hc, hv'⟩ h2⟩

theorem envDen_snoc {lv : List Value} {env : SEnv} {ls : Locals} (he : EnvDen ps base lv env ls)
    (x : Name) (c : Bool) {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) :
    EnvDen ps base lv (env ++ [⟨x, c, v⟩]) (ls ++ [⟨x, c, w⟩]) :=
  L2.append he (.cons ⟨rfl, rfl, hv⟩ .nil)

/-! ## The heap -/

theorem fields_lookup {lv : List Value} {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs)
    {k : Name} {v : SVal} (hk : r.lookup k = some v) : ∃ w, fs.lookup k = some w ∧ SVal.Den ps base lv v w := by
  induction hr with
  | nil => simp [List.lookup] at hk
  | @cons a b r fs hab _ ih =>
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨ka, va⟩ := a
    obtain ⟨kb, vb⟩ := b
    simp only at h1 h2
    subst h1
    by_cases hx : k = ka
    · subst hx; simp [List.lookup] at hk ⊢; subst hk; exact h2
    · have : (k == ka) = false := by simpa using hx
      simp only [List.lookup, this] at hk ⊢
      exact ih hk

theorem fields_set {lv : List Value} {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs)
    (k : Name) {v : SVal} {w : Value} (hv : SVal.Den ps base lv v w) :
    FieldsDen ps base lv (setFieldS r k v) (setFieldIn fs k w) := by
  induction hr with
  | nil => exact .cons ⟨rfl, hv⟩ .nil
  | @cons a b r fs hab _ ih =>
    obtain ⟨h1, h2⟩ := hab
    obtain ⟨ka, va⟩ := a
    obtain ⟨kb, vb⟩ := b
    simp only at h1 h2
    subst h1
    by_cases hx : ka = k
    · subst hx; simp only [setFieldS, setFieldIn, beq_self_eq_true, ↓reduceIte]; exact .cons ⟨rfl, hv⟩ (by assumption)
    · have : (ka == k) = false := by simpa using hx
      simp only [setFieldS, setFieldIn, this, Bool.false_eq_true, ↓reduceIte]
      exact .cons ⟨rfl, h2⟩ ih

theorem getField_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    {a : Nat} {r : SObject} (ha : sh[a]? = some r) {k : Name} {v : SVal} (hk : r.fields.lookup k = some v) :
    ∃ w, getField h (.ref (base + a)) k = .ok w ∧ SVal.Den ps base lv v w := by
  obtain ⟨fs, h1, h2⟩ := hh.2 a r ha
  obtain ⟨w, h3, h4⟩ := fields_lookup h2 hk
  exact ⟨w, by cases hk : r.kind <;> simp [getField, h1, hk, ObjectKind.make, h3], h4⟩

theorem setField_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    {a : Nat} {r : SObject} (ha : sh[a]? = some r) (k : Name) {v : SVal} {w : Value}
    (hv : SVal.Den ps base lv v w)
    (writable : r.kind = .record ∨ (r.fields.lookup k).isSome = true) :
    ∃ h', setField h (.ref (base + a)) k w = .ok h' ∧
      HeapDen ps base lv (sh.set a { r with fields := setFieldS r.fields k v }) h' := by
  obtain ⟨fs, h1, h2⟩ := hh.2 a r ha
  refine ⟨h.set (base + a) (r.kind.make (setFieldIn fs k w)), ?_, ?_, ?_⟩
  · cases hk : r.kind with
    | record => simp [setField, h1, hk, ObjectKind.make]
    | dense =>
      have hs := writable.resolve_left (by simp [hk])
      obtain ⟨old, ho⟩ := Option.isSome_iff_exists.mp hs
      obtain ⟨_, hw, _⟩ := fields_lookup h2 ho
      simp [setField, h1, hk, ObjectKind.make, hw]
  · simp [hh.1]
  · intro b r' hb
    by_cases hab : b = a
    · subst hab
      have hlt : b < sh.length := by
        rcases Nat.lt_or_ge b sh.length with hl | hl
        · exact hl
        · rw [List.getElem?_eq_none hl] at ha; cases ha
      simp only [List.getElem?_set_self hlt, Option.some.injEq] at hb
      subst hb
      have hlt' : base + b < h.length := by rw [hh.1]; omega
      exact ⟨_, by simp [List.getElem?_set_self hlt'], fields_set h2 k hv⟩
    · rw [List.getElem?_set_ne (Ne.symm hab)] at hb
      rw [List.getElem?_set_ne (by omega)]
      exact hh.2 b r' hb

theorem alloc_sound {lv : List Value} {sh : SHeap} {h : Heap} (hh : HeapDen ps base lv sh h)
    (kind : ObjectKind) {r : SRecord} {fs : List (Name × Value)} (hr : FieldsDen ps base lv r fs) :
    HeapDen ps base lv (sh ++ [⟨kind, r⟩]) (h ++ [kind.make fs]) ∧ h.length = base + sh.length := by
  refine ⟨⟨by simp [hh.1]; omega, ?_⟩, hh.1⟩
  intro a r' ha
  rcases Nat.lt_or_ge a sh.length with hl | hl
  · rw [List.getElem?_append_left hl] at ha
    obtain ⟨fs', h1, h2⟩ := hh.2 a r' ha
    have hl' : base + a < h.length := by rw [hh.1]; omega
    exact ⟨fs', by rw [List.getElem?_append_left hl']; exact h1, h2⟩
  · rw [List.getElem?_append_right hl] at ha
    have : a - sh.length = 0 := by
      rcases Nat.lt_or_ge (a - sh.length) 1 with h0 | h0
      · omega
      · rw [List.getElem?_eq_none (by simpa using h0)] at ha; cases ha
    simp only [this, List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha
    have hl' : h.length ≤ base + a := by rw [hh.1]; omega
    refine ⟨fs, ?_, hr⟩
    rw [List.getElem?_append_right hl']
    have : base + a - h.length = 0 := by rw [hh.1]; omega
    simp [this]

/-! ## Expressions without effects -/

theorem eval_max {p : Program} {path : String} {ls : Locals} {h : Heap} {e : Expr} {f g : Nat}
    {r : Value × Heap} (run : evalExpr f p path ls h e = .ok r) : evalExpr (max f g) p path ls h e = .ok r :=
  evalExpr_lift run ok_ne_fuel (Nat.le_max_left _ _)

theorem eval_max' {p : Program} {path : String} {ls : Locals} {h : Heap} {e : Expr} {f g : Nat}
    {r : Value × Heap} (run : evalExpr f p path ls h e = .ok r) : evalExpr (max g f) p path ls h e = .ok r :=
  evalExpr_lift run ok_ne_fuel (Nat.le_max_right _ _)

theorem den_u32 {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .u32) w) :
    ∃ x, w = .num x ∧ evalE ps lv s = some (.num x) ∧ 0 ≤ x ∧ x ≤ u32Max := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, rfl, hx⟩ := hasTy_u32 h2
  exact ⟨x, rfl, h1, hx⟩

theorem den_bool {lv : List Value} {s : SExpr} {w : Value} (h : SVal.Den ps base lv (.scalar s .bool) w) :
    ∃ b, w = .bool b ∧ evalE ps lv s = some (.bool b) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b, rfl⟩ := hasTy_bool h2
  exact ⟨b, rfl, h1⟩

theorem pureE_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (e : Expr) (v : SVal), pureE env sh e = some v →
      ∃ w, SVal.Den ps base lv v w ∧ ∃ f, evalExpr f p path ls h e = .ok (w, h)
  | .var x, v, hv => by
    obtain ⟨w, h1, h2⟩ := lookupS_sound he hv
    exact ⟨w, h2, 1, by simp [evalExpr, h1, bind, Except.bind, pure, Except.pure]⟩
  | .lit (.num n), v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i hn
      simp only [Option.some.injEq] at hv; subst hv
      refine ⟨.num n, ⟨?_, ?_⟩, 1, by simp [evalExpr, Lit.value]⟩
      · simp [evalE, Int.toNat_of_nonneg hn.1, hn.2]
      · simpa [hasTy] using hn
    · cases hv
  | .lit (.str _), v, hv => by simp [pureE] at hv
  | .bool b, v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.bool b, ⟨by simp [evalE], by simp [hasTy]⟩, 1, by simp [evalExpr]⟩
  | .undef, v, hv => by
    simp only [pureE, Option.some.injEq] at hv; subst hv
    exact ⟨.undef, rfl, 1, by simp [evalExpr]⟩
  | .field o k, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i a ho
      split at hv
      · rename_i r hr
        obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path o _ ho
        simp only [SVal.Den] at hw0; subst hw0
        obtain ⟨w, h1, h2⟩ := getField_sound hh hr hv
        exact ⟨w, h2, f + 1, by simp [evalExpr, hf, h1, bind, Except.bind, pure, Except.pure]⟩
      · cases hv
    · cases hv
  | .not a, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i s ha
      simp only [Option.some.injEq] at hv; subst hv
      obtain ⟨w0, hw0, f, hf⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨b, rfl, hb⟩ := den_bool hw0
      exact ⟨.bool !b, ⟨by simp [evalE, hb], by simp [hasTy]⟩, f + 1,
        by simp [evalExpr, hf, bind, Except.bind, pure, Except.pure]⟩
    · cases hv
  | .bin op a b, v, hv => by
    simp only [pureE] at hv
    split at hv
    · rename_i sa ta sb tb ha hb
      obtain ⟨wa, hwa, fa, hfa⟩ := pureE_sound he hh p path a _ ha
      obtain ⟨wb, hwb, fb, hfb⟩ := pureE_sound he hh p path b _ hb
      have run : ∀ r, binary op wa wb = .ok r →
          evalExpr (max fa fb + 1) p path ls h (.bin op a b) = .ok (r, h) := by
        intro r hr
        simp [evalExpr, eval_max hfa, eval_max' hfb, hr, bind, Except.bind, pure, Except.pure]
      cases op
      · simp at hv
      · simp at hv
      · -- lt
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨rfl, rfl⟩ := hty
          obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
          obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
          refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- gt
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨rfl, rfl⟩ := hty
          obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
          obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
          refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- le
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨rfl, rfl⟩ := hty
          obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
          obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
          refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- ge
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv
          obtain ⟨rfl, rfl⟩ := hty
          obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
          obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
          refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, compareNum], by simp [hasTy]⟩
        · cases hv
      · -- eq
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv; subst hty
          cases ta
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_bool hwa
            obtain ⟨y, rfl, hy⟩ := den_bool hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
        · cases hv
      · -- ne
        dsimp only at hv
        split at hv
        · rename_i hty
          simp only [Option.some.injEq] at hv; subst hv; subst hty
          cases ta
          · obtain ⟨x, rfl, hx, -⟩ := den_u32 hwa
            obtain ⟨y, rfl, hy, -⟩ := den_u32 hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
          · obtain ⟨x, rfl, hx⟩ := den_bool hwa
            obtain ⟨y, rfl, hy⟩ := den_bool hwb
            refine ⟨_, ?_, _, run _ rfl⟩; exact ⟨by simp [evalE, hx, hy, equalValues], by simp [hasTy]⟩
        · cases hv
    · cases hv
  | .null, v, hv | .index _ _, v, hv | .object _ _, v, hv | .call _ _, v, hv | .isInteger _, v, hv
  | .isBytes _, v, hv | .newError _ _, v, hv | .typeOf _, v, hv | .and _ _, v, hv | .or _ _, v, hv => by
    simp [pureE] at hv

theorem pureList_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (es : List Expr) (vs : List SVal), pureList env sh es = some vs →
      ∃ ws, L2 (SVal.Den ps base lv) vs ws ∧ ∃ f, evalList f p path ls h es = .ok (ws, h)
  | [], vs, hv => by
    simp only [pureList, Option.some.injEq] at hv; subst hv
    exact ⟨[], .nil, 1, by simp [evalList]⟩
  | e :: rest, vs, hv => by
    simp only [pureList, bind, Option.bind] at hv
    cases h1 : pureE env sh e with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : pureList env sh rest with
      | none => simp [h1, h2] at hv
      | some vs' =>
        simp only [h1, h2, pure, Option.some.injEq] at hv; subst hv
        obtain ⟨w, hw, f1, hf1⟩ := pureE_sound he hh p path e v h1
        obtain ⟨ws, hws, f2, hf2⟩ := pureList_sound he hh p path rest vs' h2
        refine ⟨w :: ws, .cons hw hws, max f1 f2 + 1, ?_⟩
        simp [evalList, eval_max hf1, evalList_lift hf2 ok_ne_fuel (Nat.le_max_right f1 f2),
          bind, Except.bind, pure, Except.pure]

theorem pureFields_sound {lv : List Value} {env : SEnv} {sh : SHeap} {ls : Locals} {h : Heap}
    (he : EnvDen ps base lv env ls) (hh : HeapDen ps base lv sh h) (p : Program) (path : String) :
    ∀ (fs : List (Name × Expr)) (r : SRecord), pureFields env sh fs = some r →
      ∃ vs, FieldsDen ps base lv r vs ∧ ∃ f, evalFields f p path ls h fs = .ok (vs, h)
  | [], r, hv => by
    simp only [pureFields, Option.some.injEq] at hv; subst hv
    exact ⟨[], .nil, 1, by simp [evalFields]⟩
  | (k, e) :: rest, r, hv => by
    simp only [pureFields, bind, Option.bind] at hv
    cases h1 : pureE env sh e with
    | none => simp [h1] at hv
    | some v =>
      cases h2 : pureFields env sh rest with
      | none => simp [h1, h2] at hv
      | some r' =>
        simp only [h1, h2, pure, Option.some.injEq] at hv; subst hv
        obtain ⟨w, hw, f1, hf1⟩ := pureE_sound he hh p path e v h1
        obtain ⟨ws, hws, f2, hf2⟩ := pureFields_sound he hh p path rest r' h2
        refine ⟨(k, w) :: ws, .cons ⟨rfl, hw⟩ hws, max f1 f2 + 1, ?_⟩
        simp [evalFields, eval_max hf1, evalFields_lift hf2 ok_ne_fuel (Nat.le_max_right f1 f2),
          bind, Except.bind, pure, Except.pure]

theorem params_den {lv : List Value} : ∀ (qs : List Name) {vs : List SVal} {ws : List Value},
    L2 (SVal.Den ps base lv) vs ws → qs.length = vs.length →
    EnvDen ps base lv (paramSlots qs vs) (bindParams qs ws)
  | [], _, _, _, _ => by simp [paramSlots, bindParams]; exact .nil
  | q :: qs, _, _, .cons hvw hrest, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    exact .cons ⟨rfl, rfl, hvw⟩ (params_den qs hrest hl)
  | _ :: _, _, _, .nil, hl => by simp at hl

end

/-! ## The executor is sound -/

section
variable (ps : List Value) (base : Nat)

def GV : VOut → List Value → Value × Heap → Prop
  | (v, sh, n), lv, (w, h) => SVal.Den ps base lv v w ∧ HeapDen ps base lv sh h ∧ lv.length = n

def GO : Out → List Value → Flow × Locals × Heap → Prop
  | .next st, lv, (fl, ls, h) => fl = .next ∧ Corr ps base lv st ls h
  | .ret v sh n, lv, (fl, _, h) =>
    ∃ w, fl = .ret w ∧ SVal.Den ps base lv v w ∧ HeapDen ps base lv sh h ∧ lv.length = n

def GD : Out → List Value → Locals × Heap → Prop
  | .next st, lv, (ls, h) => Corr ps base lv st ls h
  | .ret _ _ _, _, _ => False

def Good (p : Program) (k : Nat) : Prop :=
  (∀ path sh n g vs T, symCall k p path sh n g vs = some T → ∀ lv ws h, L2 (SVal.Den ps base lv) vs ws →
      HeapDen ps base lv sh h → lv.length = n →
      Sim ps lv T (GV ps base) (fun f => callFunction f p path g ws h)) ∧
  (∀ path st e T, symRhs k p path st e = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GV ps base) (fun f => evalExpr f p path ls h e)) ∧
  (∀ path c st bs T, symDecl k p path c st bs = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GD ps base) (fun f => execDecl f p path c ls h bs)) ∧
  (∀ path st s T, symStmt k p path st s = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h s)) ∧
  (∀ path st ss T, symList k p path st ss = some T → ∀ lv ls h, Corr ps base lv st ls h →
      Sim ps lv T (GO ps base) (fun f => execList f p path ls h ss))

theorem good_zero (p : Program) : Good ps base p 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    first
    | (rename_i hs _ _ _ _ _ _; simp [symCall] at hs)
    | (rename_i hs _ _ _ _; simp [symRhs] at hs)
    | (rename_i hs _ _ _ _; simp [symDecl] at hs)
    | (rename_i hs _ _ _ _; simp [symStmt] at hs)
    | (rename_i hs _ _ _ _; simp [symList] at hs)

theorem branch_step {p : Program} {path : String} {ls : Locals} {h : Heap} {c : Expr} {yes : Stmt}
    {no : Option Stmt} {fc : Nat} {b : Bool} (hfc : evalExpr fc p path ls h c = .ok (.bool b, h)) (F : Nat) :
    execStmt (max fc F + 1) p path ls h (.branch c yes no) =
      if b then execStmt (max fc F) p path ls h yes else
      match no with
      | some no => execStmt (max fc F) p path ls h no
      | none => .ok (.next, ls, h) := by
  cases b <;> cases no <;> simp [execStmt.eq_7, eval_max hfc, bind, Except.bind, pure, Except.pure]

/-- What `callFunction` does with the flow its body ended in. -/
def finish : Flow × Locals × Heap → Except Fault (Value × Heap)
  | (.next, _, h) => .ok (.undef, h)
  | (.ret v, _, h) => .ok (v, h)
  | _ => .error .stuck

theorem callFunction_body {path path' : String} {g : Name} {fn : Function}
    (hr : resolve p (p.length + 1) path g = some (path', fn)) (f : Nat) (ws : List Value) (h : Heap) :
    callFunction (f + 1) p path g ws h = execList f p path' (bindParams fn.params ws) h fn.body >>= finish := by
  simp only [callFunction.eq_2, hr]
  congr 1
  funext c
  obtain ⟨fl, ls, h'⟩ := c
  cases fl <;> rfl

section
variable {ps base} {p : Program} {k : Nat} (ih : Good ps base p k)
include ih

theorem call_good : ∀ path sh n g vs T, symCall (k + 1) p path sh n g vs = some T → ∀ lv ws h,
    L2 (SVal.Den ps base lv) vs ws → HeapDen ps base lv sh h → lv.length = n →
    Sim ps lv T (GV ps base) (fun f => callFunction f p path g ws h) := by
  intro path sh n g vs T hs lv ws h hvs hh hn
  simp only [symCall] at hs
  split at hs
  · cases hs
  · rename_i path' fn hr
    split at hs
    · -- a checked helper
      rename_i op a b hop
      simp only [Option.some.injEq] at hs; subst hs
      rcases hvs with _ | ⟨hwa, hrest⟩
      rcases hrest with _ | ⟨hwb, hnil⟩
      rcases hnil with _ | _
      obtain ⟨x, rfl, hx, hx0, hx1⟩ := den_u32 hwa
      obtain ⟨y, rfl, hy, hy0, hy1⟩ := den_u32 hwb
      have hc := helper_call hr hop ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h
      unfold Sim
      simp only [STree.run, hx, hy, checked]
      rw [if_pos ⟨hx0, hx1, hy0, hy1⟩]
      by_cases hok : 0 ≤ op.apply x y ∧ op.apply x y ≤ u32Max
      · simp only [hok, and_self, ↓reduceIte] at hc ⊢
        refine ⟨30, _, hc, ?_, heapDen_append _ hh, by simp [hn]⟩
        refine ⟨by simp [evalE, ← hn], by simpa [hasTy] using hok⟩
      · simp only [hok, ↓reduceIte] at hc ⊢
        exact ⟨30, hc⟩
    · split at hs
      · -- an entry guard
        have hgd := ‹guardTy? fn = some _›
        split at hs
        · rename_i htt
          subst htt
          simp only [Option.some.injEq] at hs; subst hs
          rcases hvs with _ | ⟨hw, hnil⟩
          rcases hnil with _ | _
          rename_i w
          have hc := guard_call hr hgd w h
          have hok := (okTy_iff _ _).2 hw.2
          simp only [hok, ↓reduceIte] at hc
          exact ⟨30, _, hc, rfl, hh, hn⟩
        · cases hs
      · -- any other function is inlined
        rename_i vs _ _ _ _
        split at hs
        · rename_i hlen
          simp only [bind, Option.bind] at hs
          cases hb : symList k p path' ⟨paramSlots fn.params vs, sh, n⟩ fn.body with
          | none => simp [hb] at hs
          | some body =>
            simp only [hb] at hs
            have hbody := ih.2.2.2.2 path' _ _ body hb lv (bindParams fn.params ws) h
              ⟨params_den fn.params hvs hlen, hh, hn⟩
            refine graft_sim hs hbody (D := fun c _ => finish c) ?_ ?_ ?_
            · intro a lv' c t' hG hrun hk
              obtain ⟨fl, ls', h'⟩ := c
              cases a with
              | next st' =>
                simp only [endCall, Option.some.injEq] at hk; subst hk
                obtain ⟨rfl, -, hh', hn'⟩ := hG
                exact ⟨0, _, rfl, rfl, hh', hn'⟩
              | ret v sh' n' =>
                simp only [endCall, Option.some.injEq] at hk; subst hk
                obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
                exact ⟨0, _, rfl, hw, hh', hn'⟩
            · intro a lv' c t' f f' r _ _ _ hc hd _
              exact ⟨f + 1, by rw [callFunction_body hr, hc]; exact hd⟩
            · intro f hc
              exact ⟨f + 1, by rw [callFunction_body hr, hc]; rfl⟩
        · cases hs

theorem rhs_good : ∀ path st e T, symRhs (k + 1) p path st e = some T → ∀ lv ls h, Corr ps base lv st ls h →
    Sim ps lv T (GV ps base) (fun f => evalExpr f p path ls h e) := by
  intro path st e T hs lv ls h hc
  obtain ⟨he, hh, hn⟩ := hc
  simp only [symRhs] at hs
  split at hs
  · rename_i g args
    simp only [bind, Option.bind] at hs
    cases hl : pureList st.env st.heap args with
    | none => simp [hl] at hs
    | some vs =>
      simp only [hl] at hs
      obtain ⟨ws, hws, f1, hf1⟩ := pureList_sound he hh p path args vs hl
      have hcall := ih.1 path st.heap st.n g vs T hs lv ws h hws hh hn
      refine sim_post hcall ?_ ?_
      · intro f a lv' b _ hb hG
        refine ⟨max f1 f + 1, b, ?_, hG⟩
        simp [evalExpr.eq_10, evalList_lift hf1 ok_ne_fuel (Nat.le_max_left f1 f),
          callFunction_lift hb ok_ne_fuel (Nat.le_max_right f1 f), bind, Except.bind]
      · intro f hb
        refine ⟨max f1 f + 1, ?_⟩
        simp [evalExpr.eq_10, evalList_lift hf1 ok_ne_fuel (Nat.le_max_left f1 f),
          callFunction_lift hb thrown_ne_fuel (Nat.le_max_right f1 f), bind, Except.bind]
  · rename_i kind fields
    cases hr : pureFields st.env st.heap fields with
    | none => simp [hr, bind, Option.bind] at hs
    | some r =>
      simp only [hr, bind, Option.bind, pure, Option.some.injEq] at hs; subst hs
      obtain ⟨fs, hfs, f1, hf1⟩ := pureFields_sound he hh p path fields r hr
      obtain ⟨hh', hlen⟩ := alloc_sound hh kind hfs
      refine ⟨f1 + 1, (.ref h.length, h ++ [kind.make fs]), ?_, ?_, hh', hn⟩
      · simp [evalExpr.eq_9, hf1, bind, Except.bind, pure, Except.pure]
      · show Value.ref h.length = Value.ref (base + st.heap.length)
        rw [hlen]
  · cases hv : pureE st.env st.heap e with
    | none => simp [hv, bind, Option.bind] at hs
    | some v =>
      simp only [hv, bind, Option.bind, pure, Option.some.injEq] at hs; subst hs
      obtain ⟨w, hw, f, hf⟩ := pureE_sound he hh p path e v hv
      exact ⟨f, _, hf, hw, hh, hn⟩

theorem decl_good : ∀ path c st bs T, symDecl (k + 1) p path c st bs = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GD ps base) (fun f => execDecl f p path c ls h bs) := by
  intro path c st bs T hs lv ls h hc
  cases bs with
  | nil =>
    simp only [symDecl, Option.some.injEq] at hs; subst hs
    exact ⟨1, (ls, h), by simp [execDecl], hc⟩
  | cons b rest =>
    obtain ⟨x, init⟩ := b
    simp only [symDecl] at hs
    split at hs
    · cases hs
    rename_i hany
    have hany' : ls.any (·.name == x) = false := by rw [← any_den hc.1 x]; simpa using hany
    cases init with
    | none =>
      have := ih.2.2.1 path c _ rest T hs lv (ls ++ [⟨x, c, .undef⟩]) h
        ⟨envDen_snoc hc.1 x c (v := .undef) rfl, hc.2.1, hc.2.2⟩
      refine sim_post this ?_ ?_
      · intro f a lv' b _ hb hG
        exact ⟨f + 1, b, by simp [execDecl.eq_3, hany', hb, bind, Except.bind, pure, Except.pure], hG⟩
      · intro f hb
        exact ⟨f + 1, by simp [execDecl.eq_3, hany', hb, bind, Except.bind, pure, Except.pure]⟩
    | some e =>
      simp only [bind, Option.bind] at hs
      cases ht : symRhs k p path st e with
      | none => simp [ht] at hs
      | some t =>
        simp only [ht] at hs
        have h1 := ih.2.1 path st e t ht lv ls h hc
        refine graft_sim hs h1 (D := fun cv f => execDecl f p path c (ls ++ [⟨x, c, cv.1⟩]) cv.2 rest) ?_ ?_ ?_
        · intro a lv' cv t' hG hrun hk
          obtain ⟨v, sh', n'⟩ := a
          obtain ⟨w, h'⟩ := cv
          obtain ⟨hw, hh', hn'⟩ := hG
          exact ih.2.2.1 path c _ rest t' hk lv' _ h'
            ⟨envDen_snoc (envDen_ext (run_ext ps t lv lv' _ hrun) hc.1) x c hw, hh', hn'⟩
        · intro a lv' cv t' f f' r _ _ _ hcv hd hr
          refine ⟨max f f' + 1, ?_⟩
          simp [execDecl.eq_3, hany', evalExpr_lift hcv ok_ne_fuel (Nat.le_max_left f f'),
            execDecl_lift hd hr (Nat.le_max_right f f'), bind, Except.bind]
        · intro f hcv
          exact ⟨f + 1, by simp [execDecl.eq_3, hany', hcv, bind, Except.bind]⟩

theorem stmt_good : ∀ path st s T, symStmt (k + 1) p path st s = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GO ps base) (fun f => execStmt f p path ls h s) := by
  intro path st s T hs lv ls h hc
  obtain ⟨he, hh, hn⟩ := hc
  cases s with
  | decl c bs =>
    simp only [symStmt] at hs
    refine sim_post (ih.2.2.1 path c st bs T hs lv ls h ⟨he, hh, hn⟩) ?_ ?_
    · intro f a lv' b _ hb hG
      cases a with
      | next st' => exact ⟨f + 1, (.next, b), by simp [execStmt.eq_2, hb, bind, Except.bind, pure, Except.pure], rfl, hG⟩
      | ret _ _ _ => exact hG.elim
    · intro f hb
      exact ⟨f + 1, by simp [execStmt.eq_2, hb, bind, Except.bind]⟩
  | assign target op e =>
    cases target with
    | var x =>
      cases op <;> simp only [symStmt] at hs <;> try cases hs
      simp only [bind, Option.bind] at hs
      cases hx : lookupS st.env x with
      | none => simp [hx] at hs
      | some v0 =>
        obtain ⟨old, hold, -⟩ := lookupS_sound he hx
        simp only [hx] at hs
        cases ht : symRhs k p path st e with
        | none => simp [ht] at hs
        | some t =>
          simp only [ht] at hs
          refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
            (D := fun cv _ => do let ls' ← store ls x cv.1; pure (.next, ls', cv.2)) ?_ ?_ ?_
          · intro a lv' cv t' hG hrun hk
            obtain ⟨v, sh', n'⟩ := a
            obtain ⟨w, h'⟩ := cv
            obtain ⟨hw, hh', hn'⟩ := hG
            cases hst : storeS st.env x v with
            | none => simp [hst] at hk
            | some env' =>
              simp only [hst, pure, Option.some.injEq] at hk; subst hk
              simp only
              obtain ⟨ls', h1, h2⟩ := storeS_sound (envDen_ext (run_ext ps t lv lv' _ hrun) he) hw hst
              exact ⟨0, (.next, ls', h'), by simp [h1, bind, Except.bind, pure, Except.pure], rfl, h2, hh', hn'⟩
          · intro a lv' cv t' f f' r _ _ _ hcv hd hr
            refine ⟨f + 1, ?_⟩
            rw [← hd]
            simp [execStmt.eq_3, hold, hcv, combine, bind, Except.bind, pure, Except.pure]
          · intro f hcv
            exact ⟨f + 1, by simp [execStmt.eq_3, hold, hcv, bind, Except.bind]⟩
    | field o key =>
      cases op <;> simp only [symStmt] at hs <;> try cases hs
      simp only [bind, Option.bind] at hs
      cases ho : pureE st.env st.heap o with
      | none => simp [ho] at hs
      | some v0 =>
        cases v0 with
        | scalar _ _ | undef => simp [ho] at hs
        | ref a =>
        cases hr : st.heap[a]? with
        | none => simp [ho, hr] at hs
        | some r =>
          cases hv : pureE st.env st.heap e with
          | none => simp [ho, hr, hv] at hs
          | some v =>
            simp only [ho, hr, hv, pure, Option.some.injEq] at hs
            split at hs
            · rename_i writable
              simp only [Option.some.injEq] at hs; subst hs
              obtain ⟨w0, hw0, f1, hf1⟩ := pureE_sound he hh p path o _ ho
              obtain ⟨w, hw, f2, hf2⟩ := pureE_sound he hh p path e v hv
              simp only [SVal.Den] at hw0; subst hw0
              obtain ⟨h', h1, h2⟩ := setField_sound hh hr key hw writable
              refine ⟨max f1 f2 + 1, (.next, ls, h'), ?_, rfl, he, h2, hn⟩
              simp [execStmt.eq_4, eval_max hf1, eval_max' hf2, combine, h1, bind, Except.bind, pure, Except.pure]
            · cases hs
  | eval e =>
    simp only [symStmt, bind, Option.bind] at hs
    cases ht : symRhs k p path st e with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
        (D := fun cv _ => .ok (.next, ls, cv.2)) ?_ ?_ ?_
      · intro a lv' cv t' hG hrun hk
        obtain ⟨v, sh', n'⟩ := a
        simp only [Option.some.injEq] at hk; subst hk
        obtain ⟨hw, hh', hn'⟩ := hG
        exact ⟨0, _, rfl, rfl, envDen_ext (run_ext ps t lv lv' _ hrun) he, hh', hn'⟩
      · intro a lv' cv t' f f' r _ _ _ hcv hd hr
        exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_5, hcv, bind, Except.bind, pure, Except.pure]⟩
      · intro f hcv
        exact ⟨f + 1, by simp [execStmt.eq_5, hcv, bind, Except.bind]⟩
  | block body =>
    simp only [symStmt, bind, Option.bind] at hs
    cases ht : symList k p path st body with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.2.2.2 path st body t ht lv ls h ⟨he, hh, hn⟩)
        (D := fun c _ => .ok (c.1, c.2.1.take ls.length, c.2.2)) ?_ ?_ ?_
      · intro a lv' c t' hG hrun hk
        obtain ⟨fl, inner, h'⟩ := c
        cases a with
        | next st' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨rfl, he', hh', hn'⟩ := hG
          refine ⟨0, _, rfl, rfl, ?_, hh', hn'⟩
          show EnvDen ps base lv' (st'.env.take st.env.length) (inner.take ls.length)
          rw [L2.length he]; exact L2.take he' _
        | ret v sh' n' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, w, rfl, hw, hh', hn'⟩
      · intro a lv' c t' f f' r _ _ _ hcv hd hr
        exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_6, hcv, bind, Except.bind, pure, Except.pure]⟩
      · intro f hcv
        exact ⟨f + 1, by simp [execStmt.eq_6, hcv, bind, Except.bind]⟩
  | branch c yes no =>
    simp only [symStmt, bind, Option.bind] at hs
    cases hcs : pureE st.env st.heap c with
    | none => simp [hcs] at hs
    | some v0 =>
    rcases v0 with ⟨s, _ | _⟩ | _ | _ <;> simp only [hcs] at hs <;> try cases hs
    · cases hy : symStmt k p path st yes with
      | none => simp [hy] at hs
      | some Y =>
        obtain ⟨w, hw, fc, hfc⟩ := pureE_sound he hh p path c _ hcs
        obtain ⟨b, rfl, hb⟩ := den_bool hw
        have step := branch_step (yes := yes) (no := no) hfc
        cases b with
        | true =>
          have hY := ih.2.2.2.1 path st yes Y hy lv ls h ⟨he, hh, hn⟩
          cases no with
          | none =>
            simp only [hy, pure, Option.some.injEq] at hs; subst hs
            refine sim_congr (by simp [STree.run, hb]) (sim_post hY ?_ ?_)
            · intro f a lv' b' _ hb' hG
              exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
            · intro f hb'
              exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
          | some no' =>
            cases hn' : symStmt k p path st no' with
            | none => simp [hy, hn'] at hs
            | some N =>
              simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
              refine sim_congr (by simp [STree.run, hb]) (sim_post hY ?_ ?_)
              · intro f a lv' b' _ hb' hG
                exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
              · intro f hb'
                exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
        | false =>
          cases no with
          | none =>
            simp only [hy, pure, Option.some.injEq] at hs; subst hs
            refine sim_congr (T := .leaf (Out.next st)) (by simp [STree.run, hb]) ?_
            exact ⟨max fc 0 + 1, (.next, ls, h), by show execStmt _ _ _ _ _ _ = _; rw [step]; rfl, rfl, he, hh, hn⟩
          | some no' =>
            cases hn' : symStmt k p path st no' with
            | none => simp [hy, hn'] at hs
            | some N =>
              simp only [hy, hn', pure, Option.some.injEq] at hs; subst hs
              have hN := ih.2.2.2.1 path st no' N hn' lv ls h ⟨he, hh, hn⟩
              refine sim_congr (by simp [STree.run, hb]) (sim_post hN ?_ ?_)
              · intro f a lv' b' _ hb' hG
                exact ⟨max fc f + 1, b', by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' ok_ne_fuel (Nat.le_max_right _ _), hG⟩
              · intro f hb'
                exact ⟨max fc f + 1, by rw [step]; simp only [↓reduceIte, Bool.false_eq_true]; exact execStmt_lift hb' thrown_ne_fuel (Nat.le_max_right _ _)⟩
  | ret value =>
    cases value with
    | none =>
      simp only [symStmt, Option.some.injEq] at hs; subst hs
      exact ⟨1, (.ret .undef, ls, h), by simp [execStmt.eq_12, pure, Except.pure], .undef, rfl, rfl, hh, hn⟩
    | some e =>
      simp only [symStmt, bind, Option.bind] at hs
      cases ht : symRhs k p path st e with
      | none => simp [ht] at hs
      | some t =>
        simp only [ht] at hs
        refine graft_sim hs (ih.2.1 path st e t ht lv ls h ⟨he, hh, hn⟩)
          (D := fun cv _ => .ok (.ret cv.1, ls, cv.2)) ?_ ?_ ?_
        · intro a lv' cv t' hG hrun hk
          obtain ⟨v, sh', n'⟩ := a
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, _, rfl, hw, hh', hn'⟩
        · intro a lv' cv t' f f' r _ _ _ hcv hd hr
          exact ⟨f + 1, by rw [← hd]; simp [execStmt.eq_13, hcv, bind, Except.bind, pure, Except.pure]⟩
        · intro f hcv
          exact ⟨f + 1, by simp [execStmt.eq_13, hcv, bind, Except.bind]⟩
  | throw e =>
    simp only [symStmt] at hs
    split at hs
    · rename_i hthrow
      simp only [Option.some.injEq] at hs; subst hs
      exact ⟨10, throw_exec hthrow ls h⟩
    · cases hs
  | loop _ _ _ | switch _ _ | brk _ | cont _ => simp [symStmt] at hs

theorem list_good : ∀ path st ss T, symList (k + 1) p path st ss = some T → ∀ lv ls h,
    Corr ps base lv st ls h → Sim ps lv T (GO ps base) (fun f => execList f p path ls h ss) := by
  intro path st ss T hs lv ls h hc
  cases ss with
  | nil =>
    simp only [symList, Option.some.injEq] at hs; subst hs
    exact ⟨1, (.next, ls, h), by simp [execList], rfl, hc⟩
  | cons s rest =>
    simp only [symList, bind, Option.bind] at hs
    cases ht : symStmt k p path st s with
    | none => simp [ht] at hs
    | some t =>
      simp only [ht] at hs
      refine graft_sim hs (ih.2.2.2.1 path st s t ht lv ls h hc)
        (D := fun c f => match c.1 with
          | .next => execList f p path c.2.1 c.2.2 rest
          | _ => .ok c) ?_ ?_ ?_
      · intro a lv' c t' hG hrun hk
        obtain ⟨fl, ls', h'⟩ := c
        cases a with
        | next st' =>
          obtain ⟨rfl, hc'⟩ := hG
          exact ih.2.2.2.2 path st' rest t' hk lv' ls' h' hc'
        | ret v sh' n' =>
          simp only [Option.some.injEq] at hk; subst hk
          obtain ⟨w, rfl, hw, hh', hn'⟩ := hG
          exact ⟨0, _, rfl, w, rfl, hw, hh', hn'⟩
      · intro a lv' c t' f f' r _ _ _ hcv hd hr
        obtain ⟨fl, ls', h'⟩ := c
        refine ⟨max f f' + 1, ?_⟩
        simp only [execList.eq_3, execStmt_lift hcv ok_ne_fuel (Nat.le_max_left f f'), bind, Except.bind]
        cases fl <;> simp only at hd ⊢ <;> first | exact hd | exact execList_lift hd hr (Nat.le_max_right f f')
      · intro f hcv
        exact ⟨f + 1, by simp [execList.eq_3, hcv, bind, Except.bind]⟩

end

theorem good (p : Program) : ∀ k, Good ps base p k
  | 0 => good_zero ps base p
  | k + 1 => let ih := good p k
    ⟨call_good ih, rhs_good ih, decl_good ih, stmt_good ih, list_good ih⟩

end

/-! ## Finished trees -/

theorem toTree_run (ps : List Value) : ∀ (T : STree Out) (tree : Tree), finishTree T = some tree → ∀ lv,
    match T.run ps lv with
    | .ok (.ret (.scalar s _) _ _) lv' => evalT ps lv tree = (match evalE ps lv' s with
        | some v => .ok v
        | none => .stuck)
    | .ok _ _ => False
    | .panic => evalT ps lv tree = .panic
    | .stuck => evalT ps lv tree = .stuck := by
  intro T
  induction T with
  | leaf a =>
    intro tree ht lv
    rcases a with _ | ⟨_ | _ | _, _, _⟩ <;> simp [finishTree] at ht
    subst ht
    simp only [STree.run, evalT]
    cases evalE ps lv _ <;> rfl
  | panic => intro tree ht lv; simp only [finishTree, Option.some.injEq] at ht; subst ht; rfl
  | branch c y n ihy ihn =>
    intro tree ht lv
    simp only [finishTree, bind, Option.bind] at ht
    cases hy : finishTree y with
    | none => simp [hy] at ht
    | some Y =>
      cases hn : finishTree n with
      | none => simp [hy, hn] at ht
      | some N =>
        simp only [hy, hn, pure, Option.some.injEq] at ht; subst ht
        have hY := ihy Y hy lv
        have hN := ihn N hn lv
        simp only [STree.run, evalT, Cond.expr]
        generalize evalE ps lv c = e
        rcases e with _ | (_ | (_ | _) | _ | _ | _ | _) <;> first | exact hY | exact hN | rfl
  | bind op a b t ih =>
    intro tree ht lv
    simp only [finishTree, bind, Option.bind] at ht
    cases h1 : finishTree t with
    | none => simp [h1] at ht
    | some T' =>
      simp only [h1, pure, Option.some.injEq] at ht; subst ht
      simp only [STree.run, evalT]
      generalize checked op (evalE ps lv a) (evalE ps lv b) = o
      rcases o with v | _ | _
      · exact ih T' h1 _
      · rfl
      · rfl

theorem canon_eval (ps lv : List Value) : ∀ s : SExpr, evalE ps lv s.canon = evalE ps lv s := by
  intro s
  induction s with
  | greater a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
    cases evalE ps lv a <;> cases evalE ps lv b <;> simp [compareNum]
    rename_i x y; cases x <;> cases y <;> simp [compareNum]
  | greaterEq a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
    cases evalE ps lv a <;> cases evalE ps lv b <;> simp [compareNum]
    rename_i x y; cases x <;> cases y <;> simp [compareNum]
  | less a b iha ihb | lessEq a b iha ihb | equal a b iha ihb | different a b iha ihb =>
    simp only [SExpr.canon, evalE, iha, ihb]
  | «not» a iha => simp only [SExpr.canon, evalE, iha]
  | param _ | «local» _ | lit _ | boolean _ => rfl

theorem canonAt_eval (ps : List Value) : ∀ (t : Tree) (lv : List Value),
    evalT ps lv (t.canonAt lv.length) = evalT ps lv t := by
  intro t
  induction t with
  | ret e => intro lv; simp [Tree.canonAt, evalT, canon_eval]
  | arith op a b => intro lv; simp [Tree.canonAt, evalT, canon_eval]
  | branch c y f ihy ihf =>
    intro lv
    simp only [Tree.canonAt, evalT, Cond.expr, canon_eval, ihy, ihf]
  | bind op a b body ih =>
    intro lv
    by_cases hb : ∃ i, body = .ret (.local i) ∧ i = lv.length
    · obtain ⟨i, rfl, rfl⟩ := hb
      unfold Tree.canonAt
      simp only [↓reduceIte, evalT, canon_eval]
      generalize checked op (evalE ps lv a) (evalE ps lv b) = o
      rcases o with v | _ | _ <;> simp [evalE]
    · have : Tree.canonAt lv.length (.bind op a b body) = .bind op a.canon b.canon (body.canonAt (lv.length + 1)) := by
        cases body with
        | ret e =>
          cases e with
          | «local» i =>
            have hi : ¬ i = lv.length := fun hi => hb ⟨i, rfl, hi⟩
            simp only [Tree.canonAt, hi, ↓reduceIte, SExpr.canon]
          | _ => rfl
        | _ => rfl
      rw [this]
      simp only [evalT, canon_eval]
      generalize checked op (evalE ps lv a) (evalE ps lv b) = o
      rcases o with v | _ | _
      · have := ih (lv ++ [v]); simp only [List.length_append, List.length_cons, List.length_nil] at this; exact this
      · rfl
      · rfl
  | panic => intro lv; rfl

theorem canon_evalT (ps : List Value) (t : Tree) : evalT ps [] t.canon = evalT ps [] t :=
  canonAt_eval ps t []



/-! ## Entry guards -/

theorem eval_guard {p : Program} {path path' : String} {ls : Locals} {h : Heap} {q g : Name} {fn : Function}
    {t : Ty} {w : Value} (hr : resolve p (p.length + 1) path g = some (path', fn)) (hg : guardTy? fn = some t)
    (hq : lookup ls q = .ok w) :
    execStmt 40 p path ls h (.eval (.call g [.var q])) = if okTy w t then .ok (.next, ls, h) else .error .thrown := by
  have hc := guard_call hr hg w h
  have hc' : callFunction 38 p path g [w] h = if okTy w t then .ok (.undef, h) else .error .thrown := by
    apply callFunction_lift hc _ (by omega)
    split <;> simp
  by_cases hok : okTy w t = true <;> simp only [hok, ↓reduceIte, Bool.false_eq_true] at hc' ⊢ <;>
    simp [execStmt.eq_5, evalExpr.eq_10, evalList, evalExpr.eq_6, hq, hc', bind, Except.bind, pure, Except.pure]

theorem guards_run {p : Program} {path : String} : ∀ (qs : List Name) (ts : List Ty) (body rest : List Stmt),
    checkGuards p path qs ts body = some rest → ∀ (ls : Locals) (ws : List Value) (h : Heap), Lookups ls qs ws →
    (allOk ws ts = true → ∀ f r, execList f p path ls h rest = r → r ≠ .error .fuel →
      ∃ F, execList F p path ls h body = r) ∧
    (allOk ws ts = false → ∃ F, execList F p path ls h body = .error .thrown) := by
  intro qs
  induction qs with
  | nil =>
    intro ts body rest hc ls ws h hl
    cases ts with
    | nil =>
      simp only [checkGuards, Option.some.injEq] at hc; subst hc
      cases ws with
      | nil => exact ⟨fun _ f r hr _ => ⟨f, hr⟩, fun hb => by simp [allOk] at hb⟩
      | cons _ _ => exact hl.elim
    | cons _ _ => simp [checkGuards] at hc
  | cons q qs ih =>
    intro ts body rest hc ls ws h hl
    unfold checkGuards at hc
    split at hc
    · simp_all
    · rename_i q0 qs0 t ts0 g q' more hqs
      simp only [List.cons.injEq] at hqs
      obtain ⟨rfl, rfl⟩ := hqs
      split at hc
      · rename_i path' fn hr
        split at hc
        · rename_i hc'
          obtain ⟨rfl, ht⟩ := hc'
          cases ws with
          | nil => exact hl.elim
          | cons w ws =>
            obtain ⟨hw, hl⟩ := hl
            have hs := eval_guard (ls := ls) (h := h) hr ht hw
            obtain ⟨ih1, ih2⟩ := ih ts0 more rest hc ls ws h hl
            simp only [allOk, Bool.and_eq_true, Bool.and_eq_false_iff]
            constructor
            · intro ⟨hok, hrest⟩ f r hrun hr'
              obtain ⟨F, hF⟩ := ih1 hrest f r hrun hr'
              simp only [hok, ↓reduceIte] at hs
              refine ⟨max 40 F + 1, ?_⟩
              simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
                execList_lift hF hr' (Nat.le_max_right 40 F), bind, Except.bind]
            · intro hbad
              by_cases hok : okTy w t = true
              · have hrest : allOk ws ts0 = false := by
                  rcases hbad with h1 | h1
                  · rw [hok] at h1; cases h1
                  · exact h1
                obtain ⟨F, hF⟩ := ih2 hrest
                simp only [hok, ↓reduceIte] at hs
                refine ⟨max 40 F + 1, ?_⟩
                simp [execList.eq_3, execStmt_lift hs ok_ne_fuel (Nat.le_max_left 40 F),
                  execList_lift hF thrown_ne_fuel (Nat.le_max_right 40 F), bind, Except.bind]
              · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hs
                exact ⟨41, by simp [execList.eq_3, hs, bind, Except.bind]⟩
        · cases hc
      · cases hc
    · cases hc

theorem init_den (vs : List Value) (base : Nat) : ∀ (qs : List Name) (ts : List Ty) (i : Nat),
    qs.length = ts.length → allOk (pad qs.length (vs.drop i)) ts = true →
    EnvDen vs base [] (initialSlots i qs ts) (bindParams qs (vs.drop i))
  | [], [], _, _, _ => by simp [initialSlots, bindParams]; exact .nil
  | q :: qs, t :: ts, i, hl, hok => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    cases hd : vs.drop i with
    | nil => simp [hd, pad, allOk, okTy] at hok
    | cons v rest =>
      rw [hd] at hok
      simp only [List.length_cons, pad, allOk, Bool.and_eq_true] at hok
      have hv : vs[i]? = some v := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      have hrest : rest = vs.drop (i + 1) := by
        have := congrArg (List.drop 1) hd
        simpa [List.drop_drop, Nat.add_comm] using this.symm
      have ih := init_den vs base qs ts (i + 1) hl (by rw [← hrest]; exact hok.2)
      rw [← hrest] at ih
      exact .cons ⟨rfl, rfl, by simpa [evalE] using hv, (okTy_iff v t).1 hok.1⟩ ih
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-! ## Soundness -/

/-- **Soundness.** If `symExport` computes `tree`, calling the export with any
arguments throws when some argument is not of its parameter type, and
otherwise returns exactly what the tree computes, or throws exactly where the
tree panics. -/
theorem symExport_sound {k : Nat} {p : Program} {path : String} {exported : Name} {tys : List Ty}
    {tree : Tree} (hs : symExport k p path exported tys = some tree) (inputs : List Input) :
    (allOk (pad tys.length (allocateAll [] inputs).1) tys = true →
      match evalT (allocateAll [] inputs).1 [] tree with
      | .ok v => ∃ f h, callExport f p path exported inputs = .ok (v, h)
      | .panic => ∃ f, callExport f p path exported inputs = .error .thrown
      | .stuck => True) ∧
    (allOk (pad tys.length (allocateAll [] inputs).1) tys = false →
      ∃ f, callExport f p path exported inputs = .error .thrown) := by
  simp only [symExport, bind, Option.bind] at hs
  cases hm : p.lookup path with
  | none => simp [hm] at hs
  | some m =>
  cases hx : m.exports.find? (·.2 == exported) with
  | none => simp [hm, hx] at hs
  | some ex =>
  obtain ⟨localName, e⟩ := ex
  cases hfn : m.function? localName with
  | none => simp [hm, hx, hfn] at hs
  | some fn =>
  simp only [hm, hx, hfn] at hs
  split at hs
  · rename_i hc
    obtain ⟨hlen, hd⟩ := hc
    cases hg : checkGuards p path fn.params tys fn.body with
    | none => simp [hg] at hs
    | some rest =>
    cases ht : symList k p path ⟨initialSlots 0 fn.params tys, [], 0⟩ rest with
    | none => simp [hg, ht] at hs
    | some T =>
    simp only [hg, ht] at hs
    generalize hal : allocateAll [] inputs = al
    obtain ⟨vs, h0⟩ := al
    simp only
    have hr := resolve_local hm hfn p.length
    have hcall : ∀ f, callExport (f + 1) p path exported inputs =
        execList f p path (bindParams fn.params vs) h0 fn.body >>= finish := by
      intro f
      rw [← callFunction_body hr]
      simp [callExport, hm, hx, hal]
    have hlk := lookups_bindParams fn.params vs hd
    rw [hlen] at hlk
    obtain ⟨hgood, hbad⟩ := guards_run fn.params tys fn.body rest hg (bindParams fn.params vs) _ h0 hlk
    constructor
    · intro hok
      have hden := init_den vs h0.length fn.params tys 0 hlen (by simpa [hlen] using hok)
      simp only [List.drop_zero] at hden
      have hsim := good vs h0.length p k |>.2.2.2.2 path _ rest T ht [] (bindParams fn.params vs) h0
        ⟨hden, ⟨by simp, fun a r hr => by simp at hr⟩, rfl⟩
      have htree := toTree_run vs T tree hs []
      unfold Sim at hsim
      revert hsim htree
      cases T.run vs [] with
      | ok a lv' =>
        intro hsim htree
        rcases a with _ | ⟨_ | _ | _, _, _⟩ <;> try exact htree.elim
        rename_i s ty sh' n'
        obtain ⟨f, ⟨fl, ls', h'⟩, hf, w, rfl, ⟨hw, -⟩, -⟩ := hsim
        rw [htree, hw]
        obtain ⟨F, hF⟩ := hgood hok f _ hf ok_ne_fuel
        exact ⟨F + 1, h', by rw [hcall, hF]; rfl⟩
      | panic =>
        intro hsim htree
        rw [htree]
        obtain ⟨f, hf⟩ := hsim
        obtain ⟨F, hF⟩ := hgood hok f _ hf thrown_ne_fuel
        exact ⟨F + 1, by rw [hcall, hF]; rfl⟩
      | stuck => intro _ htree; rw [htree]; trivial
    · intro hbad'
      obtain ⟨F, hF⟩ := hbad hbad'
      exact ⟨F + 1, by rw [hcall, hF]; rfl⟩
  · cases hs

/-- The interpreter's answer for an export is the same at every larger fuel. -/
theorem callExport_lift {f g : Nat} {p : Program} {path : String} {exported : Name} {inputs : List Input}
    {r : Except Fault (Value × Heap)} (run : callExport f p path exported inputs = r) (ne : r ≠ .error .fuel)
    (le : f ≤ g) : callExport g p path exported inputs = r := by
  unfold callExport at run ⊢
  cases hm : p.lookup path with
  | none => simp [hm] at run ⊢; exact run
  | some m =>
    cases hx : m.exports.find? (·.2 == exported) with
    | none => simp [hm, hx] at run ⊢; exact run
    | some ex =>
      simp only [hm, hx] at run ⊢
      exact callFunction_lift run ne le

end JsCore.Sym
