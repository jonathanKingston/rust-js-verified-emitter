import JsCoreScalar

/-!
# Soundness of the scalar-tree checker

`checkExport_sound`: whenever `checkExport` accepts a module, calling the
export with any arguments under the `JsCore` semantics either throws (some
argument is not of its parameter type) or behaves exactly as the tree:
returning its value, or throwing where the tree panics. The proof is by
induction over the checker's fuel and is independent of any particular
module or tree.
-/
namespace JsCore.Scalar
open JsCore
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem eq_some_getD {α : Type} {o : Option α} {d : α} (h : o.isSome = true) : o = some (o.getD d) := by
  cases o <;> simp_all

inductive Agree (params locals : List Value) : Locals → Env → Prop where
  | nil : Agree params locals [] []
  | cons {b : Binding} {x : Name} {s : SExpr} {t : Ty} {ls : Locals} {env : Env} :
      b.name = x → evalE params locals s = some b.value → hasTy b.value t →
      Agree params locals ls env → Agree params locals (b :: ls) ((x, s, t) :: env)

theorem lookup_agree {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    {x : Name} {s : SExpr} {t : Ty} (hl : env.lookup x = some (s, t)) :
    ∃ v, lookup ls x = .ok v ∧ evalE params locals s = some v ∧ hasTy v t := by
  induction ha with
  | nil => simp [List.lookup] at hl
  | @cons b y s' t' ls env hn he ht _ ih =>
    by_cases hx : y = x
    · subst hx
      have hb : (b.name == y) = true := by simp [hn]
      simp [List.lookup] at hl
      obtain ⟨rfl, rfl⟩ := hl
      exact ⟨b.value, by simp [lookup, List.find?, hb], he, ht⟩
    · have hb : (b.name == x) = false := by rw [hn]; simpa using hx
      have hxy : (x == y) = false := by simpa using Ne.symm hx
      simp [List.lookup, hxy] at hl
      obtain ⟨v, h1, h2, h3⟩ := ih hl
      exact ⟨v, by simpa [lookup, List.find?, hb] using h1, h2, h3⟩

theorem any_agree {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    {x : Name} (hx : env.any (·.1 == x) = false) : ls.any (·.name == x) = false := by
  induction ha with
  | nil => rfl
  | cons hn _ _ _ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hx ⊢
    exact ⟨by rw [hn]; exact hx.1, ih hx.2⟩

theorem agree_snoc {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    (x : Name) (c : Bool) (s : SExpr) (t : Ty) (v : Value) (hs : evalE params locals s = some v) (ht : hasTy v t) :
    Agree params locals (ls ++ [⟨x, c, v⟩]) (env ++ [(x, s, t)]) := by
  induction ha with
  | nil => exact Agree.cons rfl hs ht Agree.nil
  | cons hn he ht' _ ih => exact Agree.cons hn he ht' ih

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

theorem agree_append {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    (more : List Value) : Agree params (locals ++ more) ls env := by
  induction ha with
  | nil => exact Agree.nil
  | cons hn he ht _ ih => exact Agree.cons hn (evalE_append params locals more _ _ he) ht ih


theorem symAtom_sound {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    {e : Expr} {s : SExpr} {t : Ty} (hs : symAtom env e = some (s, t)) :
    ∃ v, evalE params locals s = some v ∧ hasTy v t ∧
      ∀ (f : Nat) (prog : Program) (path : String) (h : Heap), evalExpr (f + 1) prog path ls h e = .ok (v, h) := by
  cases e with
  | var x =>
    obtain ⟨v, h1, h2, h3⟩ := lookup_agree ha hs
    exact ⟨v, h2, h3, fun f prog path h => by simp [evalExpr, h1, bind, Except.bind, pure, Except.pure]⟩
  | lit l =>
    cases l with
    | num n =>
      simp only [symAtom] at hs
      split at hs
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        refine ⟨.num n, ?_, ?_, fun f prog path h => by simp [evalExpr, Lit.value]⟩
        · simp [evalE, Int.toNat_of_nonneg hn.1, hn.2]
        · simpa [hasTy] using hn
      · cases hs
    | str _ => simp [symAtom] at hs
  | bool b =>
    simp only [symAtom, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨.bool b, by simp [evalE], by simp [hasTy], fun f prog path h => by simp [evalExpr]⟩
  | _ => simp [symAtom] at hs

theorem hasTy_u32 {v : Value} (h : hasTy v .u32) : ∃ n, v = .num n ∧ 0 ≤ n ∧ n ≤ u32Max := by
  cases v <;> simp_all [hasTy]

theorem hasTy_bool {v : Value} (h : hasTy v .bool) : ∃ b, v = .bool b := by
  cases v <;> simp_all [hasTy]

theorem sym_sound {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    {e : Expr} {s : SExpr} {t : Ty} (hs : sym env e = some (s, t)) :
    ∃ v, evalE params locals s = some v ∧ hasTy v t ∧
      ∀ (f : Nat) (prog : Program) (path : String) (h : Heap), evalExpr (f + 2) prog path ls h e = .ok (v, h) := by
  cases e with
  | bin op a b =>
    simp only [sym, bind, Option.bind] at hs
    cases hsa : symAtom env a with
    | none => simp [hsa] at hs
    | some pa =>
      obtain ⟨sa, ta⟩ := pa
      cases hsb : symAtom env b with
      | none => simp [hsa, hsb] at hs
      | some pb =>
        obtain ⟨sb, tb⟩ := pb
        obtain ⟨va, ea, ta', ja⟩ := symAtom_sound ha hsa
        obtain ⟨vb, eb, tb', jb⟩ := symAtom_sound ha hsb
        simp only [hsa, hsb] at hs
        have run : ∀ (f : Nat) (prog : Program) (path : String) (h : Heap),
            evalExpr (f + 2) prog path ls h (.bin op a b) = (do return (← binary op va vb, h)) := by
          intro f prog path h
          simp only [evalExpr.eq_16, ja, jb]; rfl
        cases op with
        | strictEq =>
          simp only at hs
          split at hs
          · rename_i hab
            subst hab
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            cases ta with
            | u32 =>
              obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
              obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
              exact ⟨.bool (decide (x = y)), by simp [evalE, ea, eb, equalValues], by simp [hasTy], fun f prog path h => by
                rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
            | bool =>
              obtain ⟨x, rfl⟩ := hasTy_bool ta'
              obtain ⟨y, rfl⟩ := hasTy_bool tb'
              exact ⟨.bool (decide (x = y)), by simp [evalE, ea, eb, equalValues], by simp [hasTy], fun f prog path h => by
                rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | strictNe =>
          simp only at hs
          split at hs
          · rename_i hab
            subst hab
            simp only [Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            cases ta with
            | u32 =>
              obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
              obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
              exact ⟨.bool (decide (x ≠ y)), by simp [evalE, ea, eb, equalValues], by simp [hasTy], fun f prog path h => by
                rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
            | bool =>
              obtain ⟨x, rfl⟩ := hasTy_bool ta'
              obtain ⟨y, rfl⟩ := hasTy_bool tb'
              exact ⟨.bool (decide (x ≠ y)), by simp [evalE, ea, eb, equalValues], by simp [hasTy], fun f prog path h => by
                rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | lt =>
          simp only at hs
          split at hs
          · rename_i hab
            obtain ⟨rfl, rfl⟩ := hab
            simp [symCompare] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
            obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
            exact ⟨.bool (decide (x < y)), by simp [evalE, ea, eb, compareNum], by simp [hasTy], fun f prog path h => by
              rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | gt =>
          simp only at hs
          split at hs
          · rename_i hab
            obtain ⟨rfl, rfl⟩ := hab
            simp [symCompare] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
            obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
            exact ⟨.bool (decide (x > y)), by simp [evalE, ea, eb, compareNum], by simp [hasTy], fun f prog path h => by
              rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | le =>
          simp only at hs
          split at hs
          · rename_i hab
            obtain ⟨rfl, rfl⟩ := hab
            simp [symCompare] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
            obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
            exact ⟨.bool (decide (x ≤ y)), by simp [evalE, ea, eb, compareNum], by simp [hasTy], fun f prog path h => by
              rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | ge =>
          simp only at hs
          split at hs
          · rename_i hab
            obtain ⟨rfl, rfl⟩ := hab
            simp [symCompare] at hs
            obtain ⟨rfl, rfl⟩ := hs
            obtain ⟨x, rfl, -⟩ := hasTy_u32 ta'
            obtain ⟨y, rfl, -⟩ := hasTy_u32 tb'
            exact ⟨.bool (decide (x ≥ y)), by simp [evalE, ea, eb, compareNum], by simp [hasTy], fun f prog path h => by
              rw [run]; simp [binary, bind, Except.bind, pure, Except.pure]⟩
          · cases hs
        | add | sub =>
          simp only at hs
          split at hs
          · simp [symCompare] at hs
          · cases hs
  | «not» a =>
    simp only [sym, bind, Option.bind] at hs
    cases hsa : symAtom env a with
    | none => simp [hsa] at hs
    | some pa =>
      obtain ⟨sa, ta⟩ := pa
      obtain ⟨va, ea, ta', ja⟩ := symAtom_sound ha hsa
      simp only [hsa] at hs
      split at hs
      · rename_i hta
        subst hta
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨x, rfl⟩ := hasTy_bool ta'
        exact ⟨.bool !x, by simp [evalE, ea], by simp [hasTy], fun f prog path h => by
          simp only [evalExpr.eq_15, ja]; rfl⟩
      · cases hs
  | _ =>
    obtain ⟨v, h1, h2, h3⟩ := symAtom_sound ha (by simpa [sym] using hs)
    exact ⟨v, h1, h2, fun f prog path h => h3 (f + 1) prog path h⟩


theorem resolve_local {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m)
    {g : Name} {fn : Function} (hg : m.function? g = some fn) (k : Nat) :
    resolve prog (k + 1) path g = some (path, fn) := by
  simp [resolve, hm, hg, bind, Option.bind]

theorem arithHelper?_spec {fn : Function} {op : Op} {l r s : Name} (h : arithHelper? fn = some (op, l, r, s)) :
    fn.params = [l, r] ∧ fn.body = arithBody op l r s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r := by
  unfold arithHelper? at h
  split at h
  · rename_i hp hb
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hc
      exact ⟨hp, by rw [hb]; rfl, h1, h2, h3⟩
    · cases h
  · rename_i hp hb
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, rfl, rfl, rfl, h1, h2, h3⟩ := hc
      exact ⟨hp, by rw [hb]; rfl, h1, h2, h3⟩
    · cases h
  · cases h

def Finish : Outcome → Except Fault (Value × Heap) → Heap → Prop
  | .ok v, r, h => r = .ok (v, h)
  | .panic, r, _ => r = .error .thrown
  | .stuck, _, _ => True

theorem arith_call {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m)
    {g : Name} {fn : Function} (hg : m.function? g = some fn) {op : Op} {l r s : Name}
    (hh : arithHelper? fn = some (op, l, r, s)) (f : Nat) (h : Heap) (x y : Int)
    (hx : 0 ≤ x) (hx' : x ≤ u32Max) (hy : 0 ≤ y) (hy' : y ≤ u32Max) :
    Finish (checked op (some (.num x)) (some (.num y))) (callFunction (f + 13) prog path g [.num x, .num y] h) h := by
  obtain ⟨hp, hb, hlr, hsl, hsr⟩ := arithHelper?_spec hh
  simp only [callFunction.eq_2, resolve_local hm hg, hp, hb, bindParams]
  unfold u32Max at hx' hy'
  have hrl : r ≠ l := Ne.symm hlr
  have hls : l ≠ s := Ne.symm hsl
  have hrs : r ≠ s := Ne.symm hsr
  have b1 : (l == r) = false := by simpa using hlr
  have b2 : (r == l) = false := by simpa using hrl
  have b3 : (l == s) = false := by simpa using hls
  have b4 : (r == s) = false := by simpa using hrs
  have b5 : (s == l) = false := by simpa using hsl
  have b6 : (s == r) = false := by simpa using hsr
  cases op with
  | add =>
    have e : -exactLimit ≤ x + y ∧ x + y ≤ exactLimit := by unfold exactLimit; omega
    simp only [arithBody, panicStmt, execList.eq_2, Nat.add_eq, Nat.add_zero, execList.eq_3, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7,
      execStmt.eq_13, execStmt.eq_14, execDecl, evalExpr, evalList]
    by_cases o : x + y > 4294967295
    · have : ¬ (x + y ≤ 4294967295) := by omega
      simp [Finish, checked, Op.apply, u32Max, lookup, List.find?, List.any, binary, exact, e, b1, b2, b3, b4, b5, b6,
        o, this, hx, hy, hx', hy', bind, Except.bind, pure, Except.pure, Lit.value]
    · have c1 : x + y ≤ 4294967295 := by omega
      have c2 : 0 ≤ x + y := by omega
      simp [Finish, checked, Op.apply, u32Max, lookup, List.find?, List.any, binary, exact, e, b1, b2, b3, b4, b5, b6,
        o, c1, c2, hx, hy, hx', hy', bind, Except.bind, pure, Except.pure, Lit.value, execStmt.eq_6, execList.eq_2,
        execList.eq_3, List.take]
  | sub =>
    have e : -exactLimit ≤ x - y ∧ x - y ≤ exactLimit := by unfold exactLimit; omega
    simp only [arithBody, panicStmt, execList.eq_2, Nat.add_eq, Nat.add_zero, execList.eq_3, execStmt.eq_2, execStmt.eq_6, execStmt.eq_7,
      execStmt.eq_13, execStmt.eq_14, execDecl, evalExpr, evalList]
    by_cases o : x - y < 0
    · have : ¬ (y ≤ x) := by omega
      simp [Finish, checked, Op.apply, u32Max, lookup, List.find?, List.any, binary, exact, e, b1, b2, b3, b4, b5, b6,
        o, this, hx, hy, hx', hy', bind, Except.bind, pure, Except.pure, Lit.value]
    · have c1 : x - y ≤ 4294967295 := by omega
      have c2 : y ≤ x := by omega
      simp [Finish, checked, Op.apply, u32Max, lookup, List.find?, List.any, binary, exact, e, b1, b2, b3, b4, b5, b6,
        o, c1, c2, hx, hy, hx', hy', bind, Except.bind, pure, Except.pure, Lit.value, execStmt.eq_6, execList.eq_2,
        execList.eq_3, List.take]


theorem atoms_sound {params locals : List Value} {ls : Locals} {env : Env} (ha : Agree params locals ls env)
    (prog : Program) (path : String) :
    ∀ (args : List Expr) (atoms : List (SExpr × Ty)), args.mapM (symAtom env) = some atoms →
    ∃ vs : List Value, vs.length = atoms.length ∧ args.length = atoms.length ∧
      (∀ names : List Name, names.length = atoms.length →
        Agree params locals (bindParams names vs) (names.zip atoms)) ∧
      ∀ f, args.length ≤ f → ∀ h, evalList (f + 1) prog path ls h args = .ok (vs, h)
  | [], atoms, hm => by
    simp at hm; subst hm
    refine ⟨[], rfl, rfl, fun names hn => ?_, fun f _ h => by simp [evalList]⟩
    cases names with
    | nil => exact Agree.nil
    | cons _ _ => simp at hn
  | e :: rest, atoms, hm => by
    simp only [List.mapM_cons, bind, Option.bind] at hm
    cases he : symAtom env e with
    | none => simp [he] at hm
    | some a =>
      cases hr : rest.mapM (symAtom env) with
      | none => simp [he, hr] at hm
      | some as =>
        simp [he, hr, pure] at hm
        subst hm
        obtain ⟨s, t⟩ := a
        obtain ⟨v, ev, tv, jv⟩ := symAtom_sound ha he
        obtain ⟨vs, hlen, hlen', hag, hrun⟩ := atoms_sound ha prog path rest as hr
        refine ⟨v :: vs, by simp [hlen], by simp [hlen'], fun names hn => ?_, fun f hf h => ?_⟩
        · cases names with
          | nil => simp at hn
          | cons n ns =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
            exact Agree.cons rfl ev tv (hag ns hn)
        · obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
          simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
          simp [evalList, jv, hrun f hf, bind, Except.bind, pure, Except.pure]

def Matches : Outcome → Except Fault (Flow × Locals × Heap) → Prop
  | .ok v, r => ∃ ls h, r = .ok (.ret v, ls, h)
  | .panic, r => r = .error .thrown
  | .stuck, _ => True

def Returns : Outcome → Except Fault (Value × Heap) → Prop
  | .ok v, r => ∃ h, r = .ok (v, h)
  | .panic, r => r = .error .thrown
  | .stuck, _ => True

theorem Finish.returns {o : Outcome} {r : Except Fault (Value × Heap)} {h : Heap} (hf : Finish o r h) : Returns o r := by
  cases o <;> simp_all [Finish, Returns]

section steps
variable {prog : Program} {path : String} {ls : Locals} {h : Heap}

theorem list_lift {F : Nat} {s : Stmt} {rest : List Stmt} {o : Outcome}
    (hs : Matches o (execStmt F prog path ls h s)) : Matches o (execList (F + 1) prog path ls h (s :: rest)) := by
  cases o with
  | ok v =>
    obtain ⟨ls', h', e⟩ := hs
    exact ⟨ls', h', by simp [execList.eq_3, e, bind, Except.bind, pure, Except.pure]⟩
  | panic => simp only [Matches] at hs ⊢; simp [execList.eq_3, hs, bind, Except.bind]
  | stuck => trivial

theorem list_next {F : Nat} {s : Stmt} {rest : List Stmt} {ls' : Locals} {h' : Heap}
    (hs : execStmt F prog path ls h s = .ok (.next, ls', h')) :
    execList (F + 1) prog path ls h (s :: rest) = execList F prog path ls' h' rest := by
  simp [execList.eq_3, hs, bind, Except.bind]

theorem ret_lift {F : Nat} {e : Expr} {o : Outcome} (he : Returns o (evalExpr F prog path ls h e)) :
    Matches o (execStmt (F + 1) prog path ls h (.ret (some e))) := by
  cases o with
  | ok v =>
    obtain ⟨h', eq⟩ := he
    exact ⟨ls, h', by simp [execStmt.eq_13, eq, bind, Except.bind, pure, Except.pure]⟩
  | panic => simp only [Returns, Matches] at he ⊢; simp [execStmt.eq_13, he, bind, Except.bind]
  | stuck => trivial

theorem block_lift {F : Nat} {body : List Stmt} {o : Outcome} (hb : Matches o (execList F prog path ls h body)) :
    Matches o (execStmt (F + 1) prog path ls h (.block body)) := by
  cases o with
  | ok v =>
    obtain ⟨ls', h', eq⟩ := hb
    exact ⟨ls'.take ls.length, h', by simp [execStmt.eq_6, eq, bind, Except.bind, pure, Except.pure]⟩
  | panic => simp only [Matches] at hb ⊢; simp [execStmt.eq_6, hb, bind, Except.bind]
  | stuck => trivial

theorem branch_true {F : Nat} {c : Expr} {yes : Stmt} {no : Option Stmt}
    (hc : evalExpr F prog path ls h c = .ok (.bool true, h)) :
    execStmt (F + 1) prog path ls h (.branch c yes no) = execStmt F prog path ls h yes := by
  simp [execStmt.eq_7, hc, bind, Except.bind]

theorem branch_false {F : Nat} {c : Expr} {yes no : Stmt}
    (hc : evalExpr F prog path ls h c = .ok (.bool false, h)) :
    execStmt (F + 1) prog path ls h (.branch c yes (some no)) = execStmt F prog path ls h no := by
  simp [execStmt.eq_7, hc, bind, Except.bind]

theorem call_step {F : Nat} {g : Name} {args : List Expr} {vs : List Value} {h' : Heap}
    (ha : evalList F prog path ls h args = .ok (vs, h')) :
    evalExpr (F + 1) prog path ls h (.call g args) = callFunction F prog path g vs h' := by
  simp [evalExpr.eq_10, ha, bind, Except.bind]

theorem call_lift {m : Module} (hm : prog.lookup path = some m) {g : Name} {fn : Function}
    (hg : m.function? g = some fn) {F : Nat} {vs : List Value} {o : Outcome}
    (hb : Matches o (execList F prog path (bindParams fn.params vs) h fn.body)) :
    Returns o (callFunction (F + 1) prog path g vs h) := by
  cases o with
  | ok v =>
    obtain ⟨ls', h', eq⟩ := hb
    exact ⟨h', by simp [callFunction.eq_2, resolve_local hm hg, eq, bind, Except.bind, pure, Except.pure]⟩
  | panic =>
    simp only [Matches, Returns] at hb ⊢
    simp [callFunction.eq_2, resolve_local hm hg, hb, bind, Except.bind]
  | stuck => trivial

theorem decl_step {F : Nat} {x : Name} {e : Expr} {v : Value} {h' : Heap}
    (hx : ls.any (·.name == x) = false) (he : evalExpr (F + 1) prog path ls h e = .ok (v, h')) :
    execStmt (F + 3) prog path ls h (.decl true [(x, some e)]) = .ok (.next, ls ++ [⟨x, true, v⟩], h') := by
  simp [execStmt.eq_2, execDecl.eq_3, execDecl.eq_2, hx, he, bind, Except.bind, pure, Except.pure]

theorem decl_error {F : Nat} {x : Name} {e : Expr} {err : Fault}
    (hx : ls.any (·.name == x) = false) (he : evalExpr (F + 1) prog path ls h e = .error err) :
    execStmt (F + 3) prog path ls h (.decl true [(x, some e)]) = .error err := by
  simp [execStmt.eq_2, execDecl.eq_3, hx, he, bind, Except.bind]

theorem lookup_snoc {x : Name} {c : Bool} {v : Value} (hx : ls.any (·.name == x) = false) :
    lookup (ls ++ [⟨x, c, v⟩]) x = .ok v := by
  induction ls with
  | nil => simp [lookup, List.find?]
  | cons b rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at hx
    simpa [lookup, List.find?, hx.1] using ih hx.2

end steps

def cost : Nat := 24

theorem checked_ok_ty {op : Op} {a b : Option Value} {v : Value} (h : checked op a b = .ok v) : hasTy v .u32 := by
  unfold checked at h
  split at h
  · split at h
    · split at h
      · rename_i hr; cases h; simpa [hasTy] using hr
      · cases h
    · cases h
  · cases h

theorem checkBody_sound {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m) :
    ∀ (k : Nat) (env : Env) (n : Nat) (tree : Tree) (body : List Stmt), checkBody m k env n tree body = true →
    ∀ (params locals : List Value) (ls : Locals) (h : Heap) (f : Nat), Agree params locals ls env →
      locals.length = n → cost * k ≤ f →
      Matches (evalT params locals tree) (execList f prog path ls h body) := by
  intro k
  induction k with
  | zero => intro env n tree body hc; simp [checkBody] at hc
  | succ k ih =>
    intro env n tree body hc params locals ls h f ha hn hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + cost := ⟨f - cost, by unfold cost at hf ⊢; rw [Nat.mul_succ] at hf; omega⟩
    have hf : cost * k ≤ f := by rw [Nat.mul_succ] at hf; omega
    unfold checkBody at hc
    split at hc
    -- throw
    · have ht : tree = .panic := of_decide_eq_true hc
      subst ht
      show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
      simp [evalT, Matches, execList.eq_3, execStmt.eq_14, evalExpr.eq_13, evalList, evalExpr.eq_2, Lit.value,
        bind, Except.bind, pure, Except.pure]
    -- if/else
    · split at hc
      · rename_i c yes no _ _ s cond t fl hsym
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hs, hy⟩, hno⟩ := hc
        obtain ⟨v, ev, tv, jv⟩ := sym_sound ha hsym
        obtain ⟨b, rfl⟩ := hasTy_bool tv
        show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
        apply list_lift
        cases b with
        | true =>
          rw [branch_true (jv (f + 20) prog path h)]
          have e1 : evalT params locals (.branch cond t fl) = evalT params locals t := by simp [evalT, ← hs, ev]
          rw [e1]
          exact block_lift (ih env n t yes hy params locals ls h (f + 21) ha hn (by unfold cost at hf ⊢; omega))
        | false =>
          rw [branch_false (jv (f + 20) prog path h)]
          have e1 : evalT params locals (.branch cond t fl) = evalT params locals fl := by simp [evalT, ← hs, ev]
          rw [e1]
          exact block_lift (ih env n fl no hno params locals ls h (f + 21) ha hn (by unfold cost at hf ⊢; omega))
      · cases hc
    -- return g(args)
    · rename_i g args
      split at hc
      · cases hc
      · rename_i fn hg
        split at hc
        · rename_i op names hh
          obtain ⟨l, r, s⟩ := names
          unfold arithMatches at hc
          split at hc
          · rename_i a b
            split at hc
            · rename_i sa sb hsa hsb
              have ht := of_decide_eq_true hc
              subst ht
              obtain ⟨va, ea, ta, ja⟩ := symAtom_sound ha hsa
              obtain ⟨vb, eb, tb, jb⟩ := symAtom_sound ha hsb
              obtain ⟨x, rfl, hx, hx'⟩ := hasTy_u32 ta
              obtain ⟨y, rfl, hy, hy'⟩ := hasTy_u32 tb
              show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
              apply list_lift
              apply ret_lift
              simp only [evalT, ea, eb]
              rw [call_step (F := f + 21) (vs := [.num x, .num y]) (h' := h)
                (by simp [evalList, ja, jb, bind, Except.bind, pure, Except.pure])]
              exact (arith_call hm hg hh (f + 8) h x y hx hx' hy hy').returns
            · cases hc
          · cases hc
        · split at hc
          · cases hc
          · rename_i atoms hatoms
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨hlen, hk⟩, hbody⟩ := hc
            obtain ⟨vs, hvs, hargs, hag, hrun⟩ := atoms_sound ha prog path args atoms hatoms
            show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
            apply list_lift
            apply ret_lift
            rw [call_step (hrun (f + 20) (by unfold cost at hf; omega) h)]
            exact call_lift hm hg (ih (fn.params.zip atoms) n tree fn.body hbody params locals
              (bindParams fn.params vs) h (f + 20) (hag fn.params hlen) hn (by unfold cost at hf ⊢; omega))
    -- return e
    · rename_i e _
      split at hc
      · rename_i s t hsym
        have ht := of_decide_eq_true hc
        subst ht
        obtain ⟨v, ev, tv, jv⟩ := sym_sound ha hsym
        show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
        apply list_lift
        apply ret_lift
        simp only [evalT, ev]
        exact ⟨h, jv (f + 20) prog path h⟩
      · cases hc
    -- const x = g(args); ...
    · rename_i x g args rest
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hfresh, hc⟩ := hc
      have hx := any_agree ha hfresh
      split at hc
      · cases hc
      · rename_i fn hg
        split at hc
        · rename_i op names a b hh
          obtain ⟨l, r, s⟩ := names
          split at hc
          · -- bind
            rename_i sa sb op' a' b' body hsa hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨rfl, rfl, rfl⟩, hbody⟩ := hc
            obtain ⟨va, ea, ta, ja⟩ := symAtom_sound ha hsa
            obtain ⟨vb, eb, tb, jb⟩ := symAtom_sound ha hsb
            obtain ⟨x', rfl, hx1, hx1'⟩ := hasTy_u32 ta
            obtain ⟨y', rfl, hy1, hy1'⟩ := hasTy_u32 tb
            have hfin := arith_call hm hg hh (f + 7) h x' y' hx1 hx1' hy1 hy1'
            have hcall : evalExpr (f + 21) prog path ls h (.call g [a, b]) =
                callFunction (f + 20) prog path g [.num x', .num y'] h :=
              call_step (by simp [evalList, ja, jb, bind, Except.bind, pure, Except.pure])
            simp only [evalT, ea, eb]
            generalize hco : checked op' (some (.num x')) (some (.num y')) = co at hfin ⊢
            cases co with
            | ok v =>
              simp only [Finish] at hfin
              rw [hfin] at hcall
              show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
              rw [list_next (decl_step (F := f + 20) hx hcall)]
              have hloc : evalE params (locals ++ [v]) (.local n) = some v := by
                simp [evalE, ← hn]
              exact ih _ (n + 1) body rest hbody params (locals ++ [v]) _ h (f + 23)
                (agree_snoc (agree_append ha [v]) x true (.local n) .u32 v hloc (checked_ok_ty hco))
                (by simp [hn]) (by unfold cost at hf ⊢; omega)
            | panic =>
              simp only [Finish] at hfin
              rw [hfin] at hcall
              show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
              apply list_lift
              simp only [Matches]
              exact decl_error (F := f + 20) hx hcall
            | stuck => trivial
          · -- arith, then return x
            rename_i sa sb op' a' b' hsa hsb
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨rfl, rfl, rfl⟩, hret⟩ := hc
            split at hret
            · rename_i y
              have hy : y = x := by simpa using hret
              subst hy
              obtain ⟨va, ea, ta, ja⟩ := symAtom_sound ha hsa
              obtain ⟨vb, eb, tb, jb⟩ := symAtom_sound ha hsb
              obtain ⟨x', rfl, hx1, hx1'⟩ := hasTy_u32 ta
              obtain ⟨y', rfl, hy1, hy1'⟩ := hasTy_u32 tb
              have hfin := arith_call hm hg hh (f + 7) h x' y' hx1 hx1' hy1 hy1'
              have hcall : evalExpr (f + 21) prog path ls h (.call g [a, b]) =
                  callFunction (f + 20) prog path g [.num x', .num y'] h :=
                call_step (by simp [evalList, ja, jb, bind, Except.bind, pure, Except.pure])
              simp only [evalT, ea, eb]
              generalize hco : checked op' (some (.num x')) (some (.num y')) = co at hfin ⊢
              cases co with
              | ok v =>
                simp only [Finish] at hfin
                rw [hfin] at hcall
                show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
                rw [list_next (decl_step (F := f + 20) hx hcall)]
                show Matches _ (execList ((f + 22) + 1) _ _ _ _ _)
                apply list_lift
                apply ret_lift
                exact ⟨h, by simp [evalExpr.eq_6, lookup_snoc hx, bind, Except.bind, pure, Except.pure]⟩
              | panic =>
                simp only [Finish] at hfin
                rw [hfin] at hcall
                show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
                apply list_lift
                simp only [Matches]
                exact decl_error (F := f + 20) hx hcall
              | stuck => trivial
            · cases hret
          · cases hc
        · cases hc
    -- const x = e; ...
    · rename_i x e rest _
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hfresh, hc⟩ := hc
      have hx := any_agree ha hfresh
      split at hc
      · rename_i entry hsym
        obtain ⟨s, t⟩ := entry
        obtain ⟨v, ev, tv, jv⟩ := sym_sound ha hsym
        show Matches _ (execList ((f + 23) + 1) _ _ _ _ _)
        rw [list_next (decl_step (F := f + 20) hx (jv (f + 19) prog path h))]
        exact ih _ n tree rest hc params locals _ h (f + 23) (agree_snoc ha x true s t v ev tv) hn
          (by unfold cost at hf ⊢; omega)
      · cases hc
    · cases hc

def okTy : Value → Ty → Bool
  | .num n, .u32 => decide (0 ≤ n ∧ n ≤ u32Max)
  | .bool _, .bool => true
  | _, _ => false

theorem okTy_iff (v : Value) (t : Ty) : okTy v t = true ↔ hasTy v t := by
  cases v <;> cases t <;> simp [okTy, hasTy]

theorem guard?_spec {fn : Function} {t : Ty} (h : guard? fn = some t) :
    ∃ v, fn.params = [v] ∧ fn.body = (match t with | .u32 => u32GuardBody v | .bool => boolGuardBody v) := by
  unfold guard? at h
  split at h
  · rename_i v hp hb
    split at h
    · rename_i hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      cases h
      exact ⟨_, hp, by rw [hb]; rfl⟩
    · cases h
  · rename_i v hp hb
    split at h
    · rename_i hc
      subst hc
      cases h
      exact ⟨_, hp, by rw [hb]; rfl⟩
    · cases h
  · cases h

theorem guard_call {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m)
    {g : Name} {fn : Function} (hg : m.function? g = some fn) {t : Ty} (ht : guard? fn = some t)
    (F : Nat) (h : Heap) (w : Value) :
    callFunction (F + 20) prog path g [w] h = if okTy w t then .ok (.undef, h) else .error .thrown := by
  obtain ⟨v, hp, hb⟩ := guard?_spec ht
  simp only [callFunction.eq_2, resolve_local hm hg, hp, hb, bindParams]
  cases t with
  | u32 =>
    cases w with
    | num n =>
      simp only [u32GuardBody, throwCtor, execList.eq_2, execList.eq_3, execStmt.eq_6, execStmt.eq_7,
        execStmt.eq_14, evalExpr, evalList]
      by_cases h1 : n < 0
      · have : ¬ (0 ≤ n ∧ n ≤ u32Max) := by omega
        simp [okTy, this, h1, lookup, List.find?, binary, Lit.value, bind, Except.bind, pure, Except.pure]
      · by_cases h2 : n > 4294967295
        · have : ¬ (0 ≤ n ∧ n ≤ u32Max) := by unfold u32Max; omega
          have h1' : 0 ≤ n := by omega
          have h2' : 4294967295 < n := by omega
          have h3 : u32Max < n := by unfold u32Max; omega
          simp [okTy, this, h1, h2, h1', h2', h3, lookup, List.find?, binary, Lit.value, bind, Except.bind, pure, Except.pure]
        · have : 0 ≤ n ∧ n ≤ u32Max := by unfold u32Max; omega
          have h1' : 0 ≤ n := by omega
          have h2' : n ≤ 4294967295 := by omega
          simp [okTy, this, h1, h2, h1', h2', lookup, List.find?, binary, Lit.value, bind, Except.bind, pure, Except.pure,
            List.take]
    | _ =>
      simp [okTy, u32GuardBody, throwCtor, execList.eq_2, execList.eq_3, execStmt.eq_6, execStmt.eq_7,
        execStmt.eq_14, evalExpr, evalList, lookup, List.find?, Lit.value, bind, Except.bind, pure, Except.pure]
  | bool =>
    cases w <;>
    simp [okTy, boolGuardBody, throwCtor, execList.eq_2, execList.eq_3, execStmt.eq_6, execStmt.eq_7,
      execStmt.eq_14, evalExpr, evalList, lookup, List.find?, Lit.value, binary, typeName, bind, Except.bind,
      pure, Except.pure]

def Lookups (ls : Locals) : List Name → List Value → Prop
  | [], [] => True
  | p :: ps, w :: ws => lookup ls p = .ok w ∧ Lookups ls ps ws
  | _, _ => False

def allOk : List Value → List Ty → Bool
  | [], [] => true
  | w :: ws, t :: ts => okTy w t && allOk ws ts
  | _, _ => false

theorem guards_sound {prog : Program} {path : String} {m : Module} (hm : prog.lookup path = some m) :
    ∀ (ps : List Name) (ts : List Ty) (body rest : List Stmt), checkGuards m ps ts body = some rest →
    ∀ (ls : Locals) (ws : List Value) (h : Heap) (F : Nat), Lookups ls ps ws →
      execList (ps.length + F + 23) prog path ls h body =
        if allOk ws ts then execList (F + 23) prog path ls h rest else .error .thrown := by
  intro ps
  induction ps with
  | nil =>
    intro ts body rest hc ls ws h F hl
    cases ts with
    | nil =>
      simp [checkGuards] at hc; subst hc
      cases ws with
      | nil => simp [allOk]
      | cons _ _ => simp [Lookups] at hl
    | cons _ _ => simp [checkGuards] at hc
  | cons p ps ih =>
    intro ts body rest hc ls ws h F hl
    unfold checkGuards at hc
    split at hc
    · simp_all
    · rename_i p0 ps0 t ts g p' more hps
      simp only [List.cons.injEq] at hps
      obtain ⟨rfl, rfl⟩ := hps
      split at hc
      · rename_i fn hg
        split at hc
        · rename_i hc'
          obtain ⟨rfl, ht⟩ := hc'
          cases ws with
          | nil => simp [Lookups] at hl
          | cons w ws =>
            obtain ⟨hw, hl⟩ := hl
            generalize hG : ps.length + F = G
            have hcall : evalExpr (G + 22) prog path ls h (.call g [.var p']) =
                callFunction ((G + 1) + 20) prog path g [w] h :=
              call_step (vs := [w]) (h' := h)
                (by simp [evalList, evalExpr.eq_6, hw, bind, Except.bind, pure, Except.pure])
            rw [guard_call hm hg ht] at hcall
            have hlen : (p' :: ps).length + F + 23 = (G + 23) + 1 := by simp; omega
            rw [hlen]
            simp only [allOk]
            by_cases hok : okTy w t = true
            · simp only [hok, ite_true] at hcall
              have hs : execStmt (G + 23) prog path ls h (.eval (.call g [.var p'])) = .ok (.next, ls, h) := by
                simp [execStmt.eq_5, hcall, bind, Except.bind, pure, Except.pure]
              rw [list_next hs, ← hG, ih ts more rest hc ls ws h F hl]
              simp [hok]
            · simp only [hok, Bool.false_eq_true, ite_false] at hcall
              have hs : execStmt (G + 23) prog path ls h (.eval (.call g [.var p'])) = .error .thrown := by
                simp [execStmt.eq_5, hcall, bind, Except.bind]
              simp [execList.eq_3, hs, bind, Except.bind, hok]
        · cases hc
      · cases hc
    · cases hc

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

theorem agree_initial (vs : List Value) : ∀ (ps : List Name) (ts : List Ty) (i : Nat),
    ps.length = ts.length → allOk (pad ps.length (vs.drop i)) ts = true →
    Agree vs [] (bindParams ps (vs.drop i)) (initialEnv i ps ts)
  | [], [], _, _, _ => Agree.nil
  | p :: ps, t :: ts, i, hl, hok => by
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
      have ih := agree_initial vs ps ts (i + 1) hl (by rw [← hrest]; exact hok.2)
      rw [← hrest] at ih
      exact Agree.cons rfl (by simpa [evalE] using hv) ((okTy_iff v t).1 hok.1) ih
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem returns_of_matches {o : Outcome} {r : Except Fault (Flow × Locals × Heap)} (hr : Matches o r) :
    Returns o (do
      let (flow, _, h) ← r
      match flow with
      | .next => return (.undef, h)
      | .ret v => return (v, h)
      | _ => .error .stuck) := by
  cases o with
  | ok v => obtain ⟨ls, h, rfl⟩ := hr; exact ⟨h, rfl⟩
  | panic => simp only [Matches] at hr; subst hr; rfl
  | stuck => trivial

/-- **Soundness.** If `checkExport` accepts, calling the export with any
arguments either throws, when some argument is not of its parameter type, or
returns exactly what the tree computes (or throws exactly when it panics). -/
theorem checkExport_sound {k : Nat} {prog : Program} {path : String} {exported : Name} {tys : List Ty}
    {tree : Tree} (hc : checkExport k prog path exported tys tree = true) (inputs : List Input) (F : Nat)
    (hF : cost * k + tys.length + 24 ≤ F) :
    (allOk (pad tys.length (allocateAll [] inputs).1) tys = true →
      Returns (evalT (allocateAll [] inputs).1 [] tree) (callExport F prog path exported inputs)) ∧
    (allOk (pad tys.length (allocateAll [] inputs).1) tys = false →
      callExport F prog path exported inputs = .error .thrown) := by
  unfold checkExport at hc
  split at hc
  · cases hc
  · rename_i m hm
    split at hc
    · cases hc
    · rename_i localName e hfind
      split at hc
      · cases hc
      · rename_i fn hfn
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hlen, hd⟩, hc⟩ := hc
        split at hc
        · rename_i rest hg
          obtain ⟨G, rfl⟩ : ∃ G, F = (tys.length + (G + cost * k) + 23) + 1 :=
            ⟨F - (cost * k + tys.length + 24), by omega⟩
          generalize hal : allocateAll [] inputs = al
          obtain ⟨vs, h0⟩ := al
          have hcall : callExport (tys.length + (G + cost * k) + 23 + 1) prog path exported inputs =
              (do
                let (flow, _, h) ← execList (tys.length + (G + cost * k) + 23) prog path
                  (bindParams fn.params vs) h0 fn.body
                match flow with
                | .next => return (.undef, h)
                | .ret v => return (v, h)
                | _ => .error .stuck) := by
            simp [callExport, hm, hfind, hal, callFunction.eq_2, resolve_local hm hfn, bind, Except.bind]
            rfl
          have hguards := guards_sound hm fn.params tys fn.body rest hg (bindParams fn.params vs)
            (pad fn.params.length vs) h0 (G + cost * k) (lookups_bindParams fn.params vs hd)
          rw [hlen] at hguards
          rw [hcall, hguards]
          simp only
          constructor
          · intro hok
            simp only [hok, ↓reduceIte]
            apply returns_of_matches
            have hag := agree_initial vs fn.params tys 0 hlen (by simpa [hlen] using hok)
            simp only [List.drop_zero] at hag
            exact checkBody_sound hm k _ 0 tree rest hc vs [] _ h0 _ hag rfl
              (by unfold cost; omega)
          · intro hok
            simp only [hok, Bool.false_eq_true, ↓reduceIte]
            rfl
        · cases hc

end JsCore.Scalar
