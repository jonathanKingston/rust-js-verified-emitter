import JsLoops

/-!
The restricted, standalone Oxc dispatch loop. Each state reads a fresh dense
incoming array, declares locals in order and either returns a pair or assigns
a new array and state and continues. Slots number the incoming bindings first
and the remaining locals in declaration order. There are no array stores,
identity tests, escaping edge arrays or writes to the borrowed byte view.
-/
namespace JsDispatch
open JsLoops

abbrev Slot := Nat
abbrev Frame := List Value

inductive Op where
  | copy (src : Slot)
  | lit (n : Nat)
  | length (view : Slot)
  | lt (x y : Slot)
  | eq (x y : Slot)
  | indexGuard (index : Slot)
  | load (view index : Slot)
  | add (x y : Slot)

structure Edge where
  state : Nat
  slots : List Slot

inductive Exit where
  | jump (toEdge : Edge)
  | branch (test : Slot) (yes no : Edge)
  | ret (first second : Slot)

structure Block where
  arity : Nat
  body : List Op
  exit : Exit

/-- The list index is the state number. The rendered tests visit states in
descending order. Their subjects are distinct literals and every arm exits. -/
abbrev Program := List Block

def read (env : Frame) (i : Slot) : Except Fault Value :=
  match env[i]? with
  | some v => .ok v
  | none => .error .stuck

def Op.eval (env : Frame) : Op → Except Fault Value
  | .copy s => read env s
  | .lit n => if n ≤ u32Max then .ok (.num n) else .error .stuck
  | .length view => do
      let .bytes bs ← read env view | .error .stuck
      return .num bs.length
  | .lt x y => do
      let .num a ← read env x | .error .stuck
      let .num b ← read env y | .error .stuck
      return .bool (decide (a < b))
  | .eq x y => do
      let .num a ← read env x | .error .stuck
      let .num b ← read env y | .error .stuck
      return .bool (a == b)
  | .indexGuard i => do
      -- A JsLoops number is a nonnegative integer. No BigInt values are
      -- admitted. This is the static u32 cap, never another length read.
      let .num n ← read env i | .error .stuck
      if n < u32Max then .ok (.num n) else .error .thrown
  | .load view i => do
      let .bytes bs ← read env view | .error .stuck
      let .num n ← read env i | .error .stuck
      return match bs[n]? with
        | some b => .num b
        | none => .undef
  | .add x y => do primitive .add [← read env x, ← read env y]

inductive Flow where
  | cont (state : Nat) (incoming : Frame)
  | ret (first second : Value)

/-- All edge operands read the old frame before either assignment. -/
def Edge.eval (env : Frame) (edge : Edge) : Except Fault Flow := do
  return .cont edge.state (← edge.slots.mapM (read env))

def Exit.eval (env : Frame) : Exit → Except Fault Flow
  | .jump e => e.eval env
  | .branch test yes no => do
      let .bool b ← read env test | .error .stuck
      (if b then yes else no).eval env
  | .ret x y => do return .ret (← read env x) (← read env y)

def evalBody (exit : Exit) : List Op → Frame → Except Fault Flow
  | [], env => exit.eval env
  | op :: ops, env => do
      let v ← op.eval env
      evalBody exit ops (env ++ [v])

def dispatch (program : Program) (state : Nat) (incoming : Frame) : Except Fault Flow :=
  match program[state]? with
  | none => .error .thrown
  | some block =>
      if incoming.length = block.arity then evalBody block.exit block.body incoming
      else .error .stuck

/-- One unit of fuel per trip round the outer while. The pair returned by
the kernel stays private until the wrapper projects its two own properties. -/
def run (program : Program) : Nat → Nat → Frame → Except Fault (Value × Value)
  | 0, _, _ => .error .fuel
  | fuel + 1, state, incoming => do
      match ← dispatch program state incoming with
      | .cont pc next => run program fuel pc next
      | .ret a b => return (a, b)

end JsDispatch
