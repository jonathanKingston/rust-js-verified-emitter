import JsCoreRecordPaths

/-! A boolean controls which of two live word fields is read. A name
    or a branch label alone does not justify either observation. -/
namespace JsCore.RecordChoice
open JsCore.RecordGuard JsCore.RecordEntry JsCore.RecordWorker JsCore.RecordSyntax
open JsCore.Scalar

structure Arm where
  name : Name
  a : Name
  b : Name
  out : Name
  field : Read

def Arm.body (a : Arm) : List Stmt :=
  [save a.out a.field.name [a.a], .ret (some (.var a.out))]

def Arm.valid (a : Arm) (p : Program) (path k : String) : Bool :=
  decide [a.a,a.b,a.out].Nodup && resolves p path a.name [a.a,a.b] a.body && a.field.ok p path k

def arm? (p : Program) (path : String) : Stmt → Option Arm
  | .block [.ret (some (.call n _))] => do
      let f ← called p path n
      let [a,b] := f.params | none
      let stmt :: _ := f.body | none
      let (out,reader) ← RecordPaths.step? stmt
      return ⟨n,a,b,out,← readNames p path reader⟩
  | _ => none

structure Choice where
  e : RecordPaths.Shell
  arg : Name
  flag : Name
  yes : Arm
  no : Arm

def suggest (p : Program) (path publicName : String) : Option Choice := do
  let e ← RecordPaths.shell? p path publicName
  let f ← called p path e.worker
  let [a,b] := f.params | none
  let [.branch _ y (some n)] := f.body | none
  return ⟨e,a,b,← arm? p path y,← arm? p path n⟩

def worker (c : Choice) : List Stmt :=
  let call := fun (a : Arm) => Stmt.block [.ret (some (.call a.name [.var c.arg,.var c.flag]))]
  [.branch (.var c.flag) (call c.yes) (some (call c.no))]

def boundary (e : RecordPaths.Shell) : List Stmt :=
  [save e.v e.decoder.name [e.a],
   .branch (.bin .strictNe (.typeOf (.var e.b)) (.lit (.str "boolean")))
      (.block [.throw (.newError .typeError [.lit (.str "Expected a Rust bool")])]) none,
   .ret (some (.call e.worker [.var e.v,.var e.b]))]

def check (p : Program) (path publicName : String) (s : Layout) (yes no : Bool) (c : Choice) :=
  boundTo p path publicName c.e.name && decide [c.e.a,c.e.b,c.e.v].Nodup &&
  resolves p path c.e.name [c.e.a,c.e.b] (boundary c.e) && c.e.decoder.ok p path s &&
  decide (c.arg ≠ c.flag) && resolves p path c.e.worker [c.arg,c.flag] (worker c) &&
  c.yes.valid p path (key s yes) && c.no.valid p path (key s no)

def validates (p : Program) (path publicName : String) (s : Layout) (yes no : Bool) :=
  (suggest p path publicName).any (check p path publicName s yes no)

variable {p : Program} {path publicName : String} {s : Layout} {c : Choice} {yes no : Bool}

theorem checked (pass : validates p path publicName s yes no = true) :
    ∃ c, check p path publicName s yes no c = true := by
  unfold validates at pass
  cases h : suggest p path publicName with
  | none => simp [h] at pass
  | some choice => exact ⟨choice,by simpa [h] using pass⟩

theorem arm_run {a : Arm} {which : Bool} (pass : a.valid p path (key s which) = true)
    (r : Pair) (b : Bool) :
    callFunction 29 p path a.name [.ref 0,.bool b] [r.obj s] =
      .ok (.num (r.read which),[r.obj s]) := by
  simp only [Arm.valid, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨fresh,shape⟩, obs⟩ := pass
  have ne : (s.y == s.x) = false := by simpa using Ne.symm s.different
  have got : getField [r.obj s] (.ref 0) (key s which) = .ok (.num (r.read which)) := by
    cases which <;> simp [Pair.obj,Pair.read,getField,List.lookup,ne,key]
  have range : 0 ≤ r.read which ∧ r.read which ≤ u32Max := by
    cases which
    · exact r.bx
    · exact r.by'
  have read := observe_call (Read.observer obs) _ _ _ range got 6
  rw [callFunction, resolved shape]
  simp at fresh
  simp [Arm.body, save, execList.eq_3, execStmt.eq_2, execStmt.eq_13, execDecl.eq_3, execDecl.eq_2,
    evalExpr.eq_10, evalExpr.eq_6, evalList, lookup, bindParams, fresh.1.2, fresh.2,
    read, bind, Except.bind, pure, Except.pure]

theorem worker_run (pass : check p path publicName s yes no c = true) (r : Pair) (b : Bool) :
    callFunction 36 p path c.e.worker [.ref 0,.bool b] [r.obj s] =
      .ok (.num (r.read (if b then yes else no)),[r.obj s]) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨_,fresh⟩,shape⟩,y⟩,n⟩ := pass
  rw [callFunction,resolved shape]
  cases b <;> simp [worker,execList.eq_3,execStmt.eq_6,execStmt.eq_7,execStmt.eq_13,
    evalExpr.eq_10,evalExpr.eq_6,evalList,lookup,bindParams,fresh,arm_run y r,arm_run n r,
    bind,Except.bind,pure,Except.pure]

def flag : Value → Bool
  | .bool _ => true
  | _ => false

def accepted (s : Layout) (args : List Input) :=
  let (vs,h) := allocateAll [] args
  valid s h (first vs) && flag (second vs)

theorem dispatch (pass : check p path publicName s yes no c = true) (args : List Input) :
    callExport 42 p path publicName args =
    if accepted s args then
      callFunction 36 p path c.e.worker [first (allocateAll [] args).1,second (allocateAll [] args).1]
        (allocateAll [] args).2
    else .error .thrown := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨exported,fresh⟩,shape⟩,decoder⟩,_⟩,_⟩,_⟩,_⟩ := pass
  rw [RecordPaths.bound_call exported,callFunction,resolved shape]
  have decode := decode_call (GuardNames.decoder decoder) _ _ (first_ok [] args) 9
  unfold accepted
  generalize allocateAll [] args = input at decode ⊢
  obtain ⟨vs,h⟩ := input
  have normalize : bindParams [c.e.a,c.e.b] vs =
      [⟨c.e.a,false,first vs⟩,⟨c.e.b,false,second vs⟩] := by
    rcases vs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  dsimp only at decode ⊢
  rw [normalize]
  have go (a b : Value) (hd : callFunction 37 p path c.e.decoder.name [a] h =
      if valid s h a then .ok (a,h) else .error .thrown) :
      callFunction 42 p path c.e.name [a,b] h =
        if valid s h a && flag b then callFunction 36 p path c.e.worker [a,b] h
        else .error .thrown := by
    rw [callFunction,resolved shape]
    simp at fresh
    obtain ⟨⟨ab,av⟩,bv⟩ := fresh
    by_cases hv : valid s h a = true
    · cases b <;>
        simp [boundary,save,execList,execStmt,execDecl,evalExpr,evalList,lookup,bindParams,ab,av,bv,
          hd,hv,flag,binary,Lit.value,typeName,bind,Except.bind,pure,Except.pure]
      rename_i bit
      cases callFunction 36 p path c.e.worker [a,.bool bit] h <;> rfl
    · simp [boundary,save,execList.eq_3,execStmt.eq_2,execDecl.eq_3,evalExpr.eq_10,
        evalExpr.eq_6,evalList,lookup,bindParams,av,bv,hd,hv,bind,Except.bind,pure,Except.pure]
  have dispatch := go _ (second vs) decode
  rw [callFunction,resolved shape] at dispatch
  exact dispatch

theorem denies (pass : validates p path publicName s yes no = true)
    (args : List Input) (bad : accepted s args = false) :
    callExport 42 p path publicName args = .error .thrown := by
  obtain ⟨_,ok⟩ := checked pass
  rw [dispatch ok,ite_eq_right (by simp [bad])]

theorem stable (pass : validates p path publicName s yes no = true) (r : Pair) (b : Bool) :
    callExport 42 p path publicName [r.input s,.bool b] =
      .ok (.num (r.read (if b then yes else no)),[r.obj s]) := by
  obtain ⟨_,ok⟩ := checked pass
  have good : accepted s [r.input s,.bool b] = true := both s r r .same
  rw [dispatch ok,ite_eq_left good]
  exact worker_run ok r b

end JsCore.RecordChoice
