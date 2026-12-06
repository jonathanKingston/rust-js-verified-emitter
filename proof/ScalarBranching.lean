namespace ScalarBranching

inductive Equality where
  | eq | ne

def Equality.token : Equality → String
  | .eq => "==="
  | .ne => "!=="

def Equality.eval [DecidableEq α] (op : Equality) (left right : α) : Bool :=
  match op with
  | .eq => decide (left = right)
  | .ne => !decide (left = right)

-- For supported operands, a JS number is modeled by its exact natural value.
-- Booleans remain Booleans. There is no coercion between the two sorts.
def evalJsEquality [DecidableEq α] (token : String) (left right : α) : Option Bool :=
  if token == "===" then some (decide (left = right))
  else if token == "!==" then some (!decide (left = right))
  else none

theorem equality_bool (op : Equality) (left right : Bool) :
    evalJsEquality op.token left right = some (op.eval left right) := by
  cases op <;> rfl

theorem equality_u32 (op : Equality) (left right : UInt32) :
    evalJsEquality op.token left.toNat right.toNat = some (op.eval left right) := by
  cases op <;>
    simp [Equality.token, Equality.eval, evalJsEquality, UInt32.toNat_inj]

def jsIf (left : Except ε Bool) (yes no : Unit → Except ε Bool) : Except ε Bool := do
  let condition ← left
  if condition then yes () else no ()

def rustAnd (left : Except ε Bool) (right : Unit → Except ε Bool) : Except ε Bool :=
  match left with
  | .error trap => .error trap
  | .ok false => .ok false
  | .ok true => right ()

def rustOr (left : Except ε Bool) (right : Unit → Except ε Bool) : Except ε Bool :=
  match left with
  | .error trap => .error trap
  | .ok false => right ()
  | .ok true => .ok true

theorem short_circuit_and (left : Except ε Bool) (right : Unit → Except ε Bool) :
    jsIf left right (fun _ => .ok false) = rustAnd left right := by
  cases left with
  | error => rfl
  | ok value => cases value <;> rfl

theorem short_circuit_or (left : Except ε Bool) (right : Unit → Except ε Bool) :
    jsIf left (fun _ => .ok true) right = rustOr left right := by
  cases left with
  | error => rfl
  | ok value => cases value <;> rfl

-- Arm indices can repeat (grouped labels). Only the selected arm is run.
def selectArm [DecidableEq α] (value : α) (fallback : Nat) : List (α × Nat) → Nat
  | [] => fallback
  | (label, arm) :: rest => if value = label then arm else selectArm value fallback rest

theorem switch_u32 (value : UInt32) (fallback : Nat) (arms : List (UInt32 × Nat)) :
    selectArm value.toNat fallback (arms.map fun (label, arm) => (label.toNat, arm)) =
      selectArm value fallback arms := by
  induction arms with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨label, arm⟩ := pair
    simp [selectArm, UInt32.toNat_inj, ih]

end ScalarBranching

#print axioms ScalarBranching.equality_u32
#print axioms ScalarBranching.short_circuit_and
#print axioms ScalarBranching.short_circuit_or
#print axioms ScalarBranching.switch_u32
