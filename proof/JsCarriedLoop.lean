import JsLoops

/-!
Single-header loops over a stable borrowed byte view. A fresh set of
temporaries belongs to each iteration. Writes are sequential and read the
current state. Every arm terminates with continue, return or an exception,
so no arm falls through into the continuation printed after an if.
-/
namespace JsCarriedLoop
open JsLoops

inductive Slot where
  | x | y | i

structure State where
  x : Nat
  y : Nat
  i : Nat

def State.read (s : State) : Slot → Nat
  | .x => s.x
  | .y => s.y
  | .i => s.i

def State.write (s : State) (v : Nat) : Slot → State
  | .x => { s with x := v }
  | .y => { s with y := v }
  | .i => { s with i := v }

abbrev Temps := Nat → Option Nat

inductive Atom where
  | slot (s : Slot)
  | tmp (id : Nat)
  | lit (n : Nat)

def Atom.eval (s : State) (env : Temps) : Atom → Except Fault Nat
  | .slot k => .ok (s.read k)
  | .tmp id => match env id with
    | some v => .ok v
    | none => .error .stuck
  | .lit n => if n ≤ u32Max then .ok n else .error .stuck

inductive Op where
  | length
  | indexGuard (src : Slot)
  | load (index : Atom)
  | checkedAdd (src : Slot) (delta : Nat)

def Op.eval (bs : List Nat) (s : State) (env : Temps) : Op → Except Fault Nat
  | .length => .ok bs.length
  | .indexGuard src =>
    -- All carried values are integer Numbers. Hence the non-integer,
    -- negative and BigInt arms of this combined guard are unreachable.
    if s.read src < u32Max then .ok (s.read src) else .error .thrown
  | .load index => do
    let i ← index.eval s env
    match bs[i]? with
    | some b => .ok b
    | none => .error .stuck
  | .checkedAdd src delta => do
    let .num n ← primitive .add [.num (s.read src), .num delta] | .error .stuck
    return n

inductive Test where
  | lt (left right : Atom)
  | eq (left right : Atom)

def Test.eval (s : State) (env : Temps) : Test → Except Fault Bool
  | .lt a b => do return decide ((← a.eval s env) < (← b.eval s env))
  | .eq a b => do return (← a.eval s env) == (← b.eval s env)

inductive Body where
  | bind (id : Nat) (op : Op) (rest : Body)
  | write (dst : Slot) (src : Atom) (rest : Body)
  /-- An optional name binds the Boolean immediately before its sole use. -/
  | branch (saved : Option Char) (negated : Bool) (test : Test) (yes no : Body)
  | cont
  | ret (a b : Slot)

inductive Exit where
  | next (s : State)
  | done (a b : Nat)

def Body.eval (bs : List Nat) (s : State) (env : Temps) : Body → Except Fault Exit
  | .bind id op rest => do
    let v ← op.eval bs s env
    rest.eval bs s (fun j => if j = id then some v else env j)
  | .write dst src rest => do
    let v ← src.eval s env
    rest.eval bs (s.write v dst) env
  | .branch _ neg test yes no => do
    let b ← test.eval s env
    if b = neg then no.eval bs s env else yes.eval bs s env
  | .cont => .ok (.next s)
  | .ret a b => .ok (.done (s.read a) (s.read b))

def run (body : Body) (bs : List Nat) : Nat → State → Except Fault (Nat × Nat)
  | 0, _ => .error .fuel
  | k + 1, s => do
    match ← body.eval bs s (fun _ => none) with
    | .next s' => run body bs k s'
    | .done a b => return (a, b)

end JsCarriedLoop
