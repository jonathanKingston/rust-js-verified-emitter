import JsCoreScalar

/-!
# A symbolic executor for emitted JavaScript

`symExport` runs an exported JsCore function symbolically and returns the
scalar `Tree` it computes, or `none` when the code leaves the forms it
understands. It follows what the emitters print:

* `let` and `const` locals, including locals declared without a value and
  assigned later (`v0 = ...`), with JavaScript's block scoping;
* `if` with or without `else`, where a branch may fall through to the
  statements after it;
* calls to any function of the program, local or imported, which are
  inlined (the checked `u32` helpers and the entry guards are recognised by
  shape instead);
* object and dense array literals, field reads and field writes, tracked in
  a symbolic heap. Dense arrays have fixed own slots indexed by literal keys;
* `Uint8Array` arguments: their `length` and in-range byte reads;
* `+=` on `u32` locals whose result stays in range;
* `switch` on a `u32` with numeric cases, `default` and fall-through;
* labelled or unlabelled `while` loops with `break` and `continue`. A loop is
  summarised once: every mutable scalar local becomes part of the loop state,
  locals not yet assigned may hold anything, and the body must leave every
  other local and the heap as it found them.

`symExport_sound` (in `JsCoreSymSound.lean`) proves once, for every program,
that calling the export behaves exactly as the computed tree. A certificate
then only has to compare that tree with the one Aeneas exports for the Rust
source (`Tree.canon` puts both in one normal form) or prove a property of it.

The executor is fail-closed: anything it does not model makes it return
`none`.
-/
namespace JsCore.Sym
open JsCore JsCore.Scalar

/-! ## Recognised helpers -/

/-- `throw new C("message")`, alone or as the only statement of a block. -/
def isThrow : Stmt → Bool
  | .throw (.newError _ [.lit (.str _)]) => true
  | .block [.throw (.newError _ [.lit (.str _)])] => true
  | _ => false

def isEmptyElse : Option Stmt → Bool
  | none => true
  | some (.block []) => true
  | _ => false

/-- A checked `u32` helper: `const s = l op r; if (s out of range) throw ...; return s;` -/
def helper? (fn : Function) : Option Op :=
  match fn.params, fn.body with
  | [l, r], [.decl true [(s, some (.bin bop (.var l') (.var r')))],
      .branch (.bin cop (.var s1) (.lit (.num bound))) yes no, .ret (some (.var s2))] =>
    if l' = l ∧ r' = r ∧ s1 = s ∧ s2 = s ∧ l ≠ r ∧ s ≠ l ∧ s ≠ r ∧ isThrow yes = true ∧
        isEmptyElse no = true then
      if bop = .add ∧ cop = .gt ∧ bound = 4294967295 then some .add
      else if bop = .sub ∧ cop = .lt ∧ bound = 0 then some .sub
      else none
    else none
  | _, _ => none

/-- An entry guard, in the shapes the emitters print. -/
def guardTy? (fn : Function) : Option Ty :=
  match fn.params, fn.body with
  | [v], [.branch (.isInteger (.var v1))
      (.block [.branch (.bin .lt (.var v2) (.lit (.num 0))) t1 none,
               .branch (.bin .gt (.var v3) (.lit (.num 4294967295))) t2 none]) (some t3)] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ isThrow t1 = true ∧ isThrow t2 = true ∧ isThrow t3 = true then
      some .u32 else none
  | [v], [.branch (.or (.or (.not (.isInteger (.var v1))) (.bin .lt (.var v2) (.lit (.num 0))))
      (.bin .gt (.var v3) (.lit (.num 4294967295)))) t none] =>
    if v1 = v ∧ v2 = v ∧ v3 = v ∧ isThrow t = true then some .u32 else none
  | [v], [.branch (.bin .strictNe (.typeOf (.var v1)) (.lit (.str "boolean"))) t none] =>
    if v1 = v ∧ isThrow t = true then some .bool else none
  | [v], [.branch (.or (.not (.isBytes (.var v1)))
      (.bin .gt (.field (.var v2) "length") (.lit (.num 4294967295)))) t none] =>
    if v1 = v ∧ v2 = v ∧ isThrow t = true then some .bytes else none
  | _, _ => none

/-! ## Symbolic state -/

inductive SVal where
  | scalar (s : SExpr) (t : Ty)
  | undef
  /-- An object created by the code itself: index into the symbolic heap. -/
  | ref (address : Nat)
  /-- The byte array passed as argument `param`. -/
  | bytes (param : Nat)
  /-- A local whose value is not tracked (one not yet assigned on entry to a
  loop). Reading it is refused. -/
  | havoc
  deriving DecidableEq, Repr

structure Slot where
  name : Name
  constant : Bool
  value : SVal
  deriving Repr

abbrev SEnv := List Slot
abbrev SRecord := List (Name × SVal)
structure SObject where
  kind : ObjectKind
  fields : SRecord
  deriving DecidableEq, Repr

/-- The objects allocated since the call began, in order. -/
abbrev SHeap := List SObject

structure St where
  env : SEnv
  heap : SHeap
  /-- Number of checked results bound so far (the tree's locals). -/
  n : Nat
  deriving Repr

/-- What a statement can end in. -/
inductive Out where
  | next (st : St)
  | ret (value : SVal) (heap : SHeap) (n : Nat)
  | brk (label : Option Name) (st : St)
  | cont (label : Option Name) (st : St)
  deriving Repr

/-- Symbolic results: a tree of branches and checked operations whose
leaves are the possible results. -/
inductive STree (α : Type) where
  | leaf (a : α)
  | panic
  | branch (c : SExpr) (yes no : STree α)
  | bind (op : Op) (a b : SExpr) (body : STree α)
  /-- Bind a value that may be undefined (then the tree is stuck). -/
  | let_ (e : SExpr) (body : STree α)
  /-- A summarised loop, then the rest. -/
  | loop (init : List SExpr) (body : Tree) (after : STree α)
  deriving Repr

def STree.graft {α β : Type} : STree α → (α → Option (STree β)) → Option (STree β)
  | .leaf a, k => k a
  | .panic, _ => some .panic
  | .branch c y n, k => do return .branch c (← y.graft k) (← n.graft k)
  | .bind op a b t, k => do return .bind op a b (← t.graft k)
  | .let_ e t, k => do return .let_ e (← t.graft k)
  | .loop i b a, k => do return .loop i b (← a.graft k)

def lookupS (env : SEnv) (x : Name) : Option SVal := (env.find? (·.name == x)).map (·.value)

/-- Assign a declared, non-`const` local. -/
def storeS : SEnv → Name → SVal → Option SEnv
  | [], _, _ => none
  | b :: rest, x, v =>
    if b.name == x then
      if b.constant then none else some ({ b with value := v } :: rest)
    else (b :: ·) <$> storeS rest x v

def setFieldS : SRecord → Name → SVal → SRecord
  | [], k, v => [(k, v)]
  | (k', v') :: rest, k, v => if k' == k then (k, v) :: rest else (k', v') :: setFieldS rest k v

/-! ## Expressions without effects -/

def pureE (env : SEnv) (sh : SHeap) : Expr → Option SVal
  | .var x => match lookupS env x with
    | some .havoc => none
    | v => v
  | .lit (.num n) => if 0 ≤ n ∧ n ≤ u32Max then some (.scalar (.lit n.toNat) .u32) else none
  | .bool b => some (.scalar (.boolean b) .bool)
  | .undef => some .undef
  | .field o k => match pureE env sh o with
    | some (.ref a) => match sh[a]? with
      | some r => r.fields.lookup k
      | none => none
    | some (.bytes i) => if k = "length" then some (.scalar (.byteLen i) .u32) else none
    | _ => none
  | .not a => match pureE env sh a with
    | some (.scalar s .bool) => some (.scalar (.not s) .bool)
    | _ => none
  | .bin op a b => match pureE env sh a, pureE env sh b with
    | some (.scalar sa ta), some (.scalar sb tb) =>
      match op with
      | .strictEq => if ta = tb then some (.scalar (.equal sa sb) .bool) else none
      | .strictNe => if ta = tb then some (.scalar (.different sa sb) .bool) else none
      | .lt => if ta = .u32 ∧ tb = .u32 then some (.scalar (.less sa sb) .bool) else none
      | .gt => if ta = .u32 ∧ tb = .u32 then some (.scalar (.greater sa sb) .bool) else none
      | .le => if ta = .u32 ∧ tb = .u32 then some (.scalar (.lessEq sa sb) .bool) else none
      | .ge => if ta = .u32 ∧ tb = .u32 then some (.scalar (.greaterEq sa sb) .bool) else none
      | _ => none
    | _, _ => none
  | _ => none

def pureFields (env : SEnv) (sh : SHeap) : List (Name × Expr) → Option SRecord
  | [] => some []
  | (k, e) :: rest => do return (k, ← pureE env sh e) :: (← pureFields env sh rest)

def pureList (env : SEnv) (sh : SHeap) : List Expr → Option (List SVal)
  | [] => some []
  | e :: rest => do return (← pureE env sh e) :: (← pureList env sh rest)

def paramSlots : List Name → List SVal → SEnv
  | p :: ps, v :: vs => ⟨p, false, v⟩ :: paramSlots ps vs
  | _, _ => []

/-- A value and the heap and local count after computing it. -/
abbrev VOut := SVal × SHeap × Nat

def endCall : Out → Option (STree VOut)
  | .next st => some (.leaf (.undef, st.heap, st.n))
  | .ret v sh n => some (.leaf (v, sh, n))
  | _ => none

/-- Leave a block or `switch` whose scope began with `n` locals. -/
def closeScope (n : Nat) : Out → Out
  | .next st => .next { st with env := st.env.take n }
  | .brk l st => .brk l { st with env := st.env.take n }
  | .cont l st => .cont l { st with env := st.env.take n }
  | o => o

/-- What a `switch` hands on: an unlabelled `break` ends it. -/
def endSwitch : Out → Out
  | .brk none st => .next st
  | o => o

/-- The `case` tests of a `switch` on the `u32` value `s`, in order. `run j`
runs the statements from clause `j` on; `dflt` runs when no case matches. -/
def switchChain (run : Nat → Option (STree Out)) (s : SExpr) (dflt : Option (STree Out)) :
    Nat → List (Option Lit × List Stmt) → Option (STree Out)
  | _, [] => dflt
  | j, (some (.num n), _) :: rest =>
    if 0 ≤ n ∧ n ≤ u32Max then do
      return .branch (.equal s (.lit n.toNat)) (← run j) (← switchChain run s dflt (j + 1) rest)
    else none
  | j, (none, _) :: rest => switchChain run s dflt (j + 1) rest
  | _, (some (.str _), _) :: _ => none

/-! ## Loops -/

/-- The state at the head of a loop: each mutable scalar local becomes a
fresh tree local (numbered from `n`), and each mutable local still
`undefined` may hold anything. Returns the new locals and the initial state. -/
def generalizeEnv : Nat → SEnv → SEnv × List SExpr
  | _, [] => ([], [])
  | n, b :: rest =>
    if b.constant then
      let r := generalizeEnv n rest
      (b :: r.1, r.2)
    else match b.value with
      | .scalar s t =>
        let r := generalizeEnv (n + 1) rest
        ({ b with value := .scalar (.local n) t } :: r.1, s :: r.2)
      | .undef =>
        let r := generalizeEnv n rest
        ({ b with value := .havoc } :: r.1, r.2)
      | _ =>
        let r := generalizeEnv n rest
        (b :: r.1, r.2)

/-- A slot of the loop state: mutable and scalar at the loop head. -/
def isState (b : Slot) : Bool :=
  !b.constant && match b.value with
    | .scalar _ _ => true
    | _ => false

/-- The new loop state at the end of an iteration: the head `env` and the
locals `env'` there must agree except in state slots (same type) and
untracked ones. -/
def loopVals : SEnv → SEnv → Option (List SExpr)
  | [], [] => some []
  | a :: as, b :: bs =>
    if a.name = b.name ∧ a.constant = b.constant then
      if isState a then match a.value, b.value with
        | .scalar _ t, .scalar s t' => if t = t' then (s :: ·) <$> loopVals as bs else none
        | _, _ => none
      else if a.value = .havoc then loopVals as bs
      else if a.value = b.value then loopVals as bs
      else none
    else none
  | _, _ => none

def loopVars (n m : Nat) : List SExpr := (List.range m).map fun i => .local (n + i)

/-- How an iteration of the loop labelled `label`, with head state `head`,
ends. -/
def loopLeaf (label : Option Name) (head : St) : Out → Option Tree
  | .next st => if st.heap = head.heap then .next <$> loopVals head.env st.env else none
  | .cont l st =>
    if (l = none ∨ l = label) ∧ st.heap = head.heap then .next <$> loopVals head.env st.env else none
  | .brk l st =>
    if (l = none ∨ l = label) ∧ st.heap = head.heap then .exit <$> loopVals head.env st.env else none
  | .ret _ _ _ => none

/-- Turn a symbolic tree into a `Tree`, ending each path as `leaf` says. -/
def finishWith (leaf : Out → Option Tree) : STree Out → Option Tree
  | .leaf o => leaf o
  | .panic => some .panic
  | .branch c y n => do return .branch (.atom c) (← finishWith leaf y) (← finishWith leaf n)
  | .bind op a b t => do return .bind op a b (← finishWith leaf t)
  | .let_ e t => do return .let_ e (← finishWith leaf t)
  | .loop i b a => do return .loop i b (← finishWith leaf a)

def finishLoop (label : Option Name) (head : St) : STree Out → Option Tree :=
  finishWith (loopLeaf label head)

/-! ## Statements -/

mutual
def symCall : Nat → Program → String → SHeap → Nat → Name → List SVal → Option (STree VOut)
  | 0, _, _, _, _, _, _ => none
  | k + 1, p, path, sh, n, g, args =>
    match resolve p (p.length + 1) path g with
    | none => none
    | some (path', fn) =>
      match helper? fn, args with
      | some op, [.scalar a .u32, .scalar b .u32] =>
        some (.bind op a b (.leaf (.scalar (.local n) .u32, sh, n + 1)))
      | _, _ => match guardTy? fn, args with
        | some t, [.scalar _ t'] => if t = t' then some (.leaf (.undef, sh, n)) else none
        | _, _ =>
          if fn.params.length = args.length then do
            let body ← symList k p path' ⟨paramSlots fn.params args, sh, n⟩ fn.body
            body.graft endCall
          else none

/-- A right-hand side: a call, an object literal, or an expression without effects. -/
def symRhs : Nat → Program → String → St → Expr → Option (STree VOut)
  | 0, _, _, _, _ => none
  | k + 1, p, path, st, e =>
    match e with
    | .call g args => do
      let vs ← pureList st.env st.heap args
      symCall k p path st.heap st.n g vs
    | .object kind fields => do
      let r ← pureFields st.env st.heap fields
      return .leaf (.ref st.heap.length, st.heap ++ [⟨kind, r⟩], st.n)
    | .index o i => do
      let .bytes j ← pureE st.env st.heap o | none
      let .scalar s .u32 ← pureE st.env st.heap i | none
      return .let_ (.byteAt j s) (.leaf (.scalar (.local st.n) .u32, st.heap, st.n + 1))
    | e => do return .leaf (← pureE st.env st.heap e, st.heap, st.n)

def symDecl : Nat → Program → String → Bool → St → List (Name × Option Expr) → Option (STree Out)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, st, [] => some (.leaf (.next st))
  | k + 1, p, path, c, st, (x, init) :: rest =>
    if st.env.any (·.name == x) then none else
    match init with
    | none => symDecl k p path c { st with env := st.env ++ [⟨x, c, .undef⟩] } rest
    | some e => do
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => symDecl k p path c ⟨st.env ++ [⟨x, c, v⟩], sh, n⟩ rest

def symStmt : Nat → Program → String → St → Stmt → Option (STree Out)
  | 0, _, _, _, _ => none
  | k + 1, p, path, st, s =>
    match s with
    | .decl c bindings => symDecl k p path c st bindings
    | .assign (.var x) .set e => do
      let _ ← lookupS st.env x
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => do return .leaf (.next ⟨← storeS st.env x v, sh, n⟩)
    | .assign (.var x) .add e => do
      let .scalar a .u32 ← lookupS st.env x | none
      let .scalar b .u32 ← pureE st.env st.heap e | none
      let env ← storeS st.env x (.scalar (.local st.n) .u32)
      return .let_ (.plus a b) (.leaf (.next ⟨env, st.heap, st.n + 1⟩))
    | .assign (.field o key) .set e => do
      let .ref a ← pureE st.env st.heap o | none
      let r ← st.heap[a]?
      let v ← pureE st.env st.heap e
      if r.kind = .record ∨ (r.fields.lookup key).isSome = true then
        let updated := { r with fields := setFieldS r.fields key v }
        return .leaf (.next { st with heap := st.heap.set a updated })
      else none
    | .eval e => do
      let t ← symRhs k p path st e
      t.graft fun (_, sh, n) => some (.leaf (.next ⟨st.env, sh, n⟩))
    | .block body => do
      let t ← symList k p path st body
      t.graft fun o => some (.leaf (closeScope st.env.length o))
    | .branch c yes no => do
      let .scalar s .bool ← pureE st.env st.heap c | none
      let y ← symStmt k p path st yes
      let n ← match no with
        | some no => symStmt k p path st no
        | none => some (.leaf (.next st))
      return .branch s y n
    | .ret none => some (.leaf (.ret .undef st.heap st.n))
    | .ret (some e) => do
      let t ← symRhs k p path st e
      t.graft fun (v, sh, n) => some (.leaf (.ret v sh n))
    | .throw e => if isThrow (.throw e) = true then some .panic else none
    | .brk l => some (.leaf (.brk l st))
    | .cont l => some (.leaf (.cont l st))
    | .switch subject clauses => do
      let .scalar s .u32 ← pureE st.env st.heap subject | none
      let run := fun j => symList k p path st ((clauses.drop j).flatMap (·.2))
      let dflt := match clauses.findIdx? (·.1.isNone) with
        | some j => run j
        | none => some (.leaf (.next st))
      let t ← switchChain run s dflt 0 clauses
      t.graft fun o => some (.leaf (endSwitch (closeScope st.env.length o)))
    | .loop label c body => do
      let g := generalizeEnv st.n st.env
      let head : St := ⟨g.1, st.heap, st.n + g.2.length⟩
      let .scalar cs .bool ← pureE head.env head.heap c | none
      let b ← symStmt k p path head body
      let bt ← finishLoop label head b
      return .loop g.2 (.branch (.atom cs) bt (.exit (loopVars st.n g.2.length))) (.leaf (.next head))
    | _ => none

def symList : Nat → Program → String → St → List Stmt → Option (STree Out)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, st, [] => some (.leaf (.next st))
  | k + 1, p, path, st, s :: rest => do
    let t ← symStmt k p path st s
    t.graft fun o => match o with
      | .next st' => symList k p path st' rest
      | o => some (.leaf o)
end

/-! ## Entry -/

/-- Every parameter is checked by its guard, in order. -/
def checkGuards (p : Program) (path : String) : List Name → List Ty → List Stmt → Option (List Stmt)
  | [], [], rest => some rest
  | q :: qs, t :: ts, .eval (.call g [.var q']) :: rest =>
    match resolve p (p.length + 1) path g with
    | some (_, fn) => if q' = q ∧ guardTy? fn = some t then checkGuards p path qs ts rest else none
    | none => none
  | _, _, _ => none

def initialSlots : Nat → List Name → List Ty → SEnv
  | i, q :: qs, .bytes :: ts => ⟨q, false, .bytes i⟩ :: initialSlots (i + 1) qs ts
  | i, q :: qs, t :: ts => ⟨q, false, .scalar (.param i) t⟩ :: initialSlots (i + 1) qs ts
  | _, _, _ => []

def scalarFields : SRecord → Option (List (Name × SExpr))
  | [] => some []
  | (k, .scalar s _) :: rest => do return (k, s) :: (← scalarFields rest)
  | _ => none

/-- A finished body returns a scalar or a fresh record of scalars. -/
def finishLeaf : Out → Option Tree
  | .ret (.scalar s _) _ _ => some (.ret s)
  | .ret (.ref a) sh _ => match sh[a]? with
    | some ⟨.record, fs⟩ => .record <$> scalarFields fs
    | _ => none
  | _ => none

def finishTree : STree Out → Option Tree := finishWith finishLeaf

/-- The tree computed by the function `path` exports as `exported`, whose
parameters are guarded to `tys`. -/
def symExport (k : Nat) (p : Program) (path : String) (exported : Name) (tys : List Ty) : Option Tree := do
  let m ← p.lookup path
  let (localName, _) ← m.exports.find? (·.2 == exported)
  let fn ← m.function? localName
  if fn.params.length = tys.length ∧ distinct fn.params = true then
    let rest ← checkGuards p path fn.params tys fn.body
    let t ← symList k p path ⟨initialSlots 0 fn.params tys, [], 0⟩ rest
    finishTree t
  else none

/-! ## A normal form for trees -/

def _root_.JsCore.Scalar.SExpr.canon : SExpr → SExpr
  | .greater a b => .less b.canon a.canon
  | .greaterEq a b => .lessEq b.canon a.canon
  | .less a b => .less a.canon b.canon
  | .lessEq a b => .lessEq a.canon b.canon
  | .equal a b => .equal a.canon b.canon
  | .different a b => .different a.canon b.canon
  | .not a => .not a.canon
  | .plus a b => .plus a.canon b.canon
  | .byteAt i a => .byteAt i a.canon
  | e => e

/-- Comparisons face one way, conditions are plain expressions, and a checked
operation whose result is returned at once is an `arith` leaf. `n` is the
number of locals bound above. -/
def _root_.JsCore.Scalar.Tree.canonAt : Nat → Tree → Tree
  | _, .ret e => .ret e.canon
  | _, .arith op a b => .arith op a.canon b.canon
  | n, .branch c y f => .branch (.atom c.expr.canon) (canonAt n y) (canonAt n f)
  | n, .bind op a b body =>
    match body with
    | .ret (.local i) => if i = n then .arith op a.canon b.canon else .bind op a.canon b.canon (.ret (.local i))
    | body => .bind op a.canon b.canon (canonAt (n + 1) body)
  | _, .panic => .panic
  | n, .let_ e body => .let_ e.canon (canonAt (n + 1) body)
  | _, t => t

def _root_.JsCore.Scalar.Tree.canon (t : Tree) : Tree := t.canonAt 0

end JsCore.Sym
