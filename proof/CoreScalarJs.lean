import CoreAddJs

/- Core's scalar blocks and the private JavaScript functions each block becomes.
   Names are normalized to numeric IDs. The model takes Number operands in the
   u32 domain and uses one panic outcome for both checked arithmetic failures. -/
namespace CoreScalarJs

inductive Value where
  | num (value : Nat)
  | bool (value : Bool)
  deriving DecidableEq

inductive Fault where
  | invalid | panic | fuel
  deriving DecidableEq

abbrev Eval := Except Fault
abbrev Env := List (Nat × Value)

inductive Operand where
  | literal (value : Value)
  | local (id : Nat)

def read (env : Env) : Operand → Eval Value
  | .literal value => .ok value
  | .local id => match env.lookup id with
    | some value => .ok value
    | none => .error .invalid

def readBool (env : Env) (id : Nat) : Eval Bool := do
  let .bool flag ← read env (.local id) | .error .invalid
  pure flag

inductive Compare where
  | eq | ne | lt | le | gt | ge

def compare (op : Compare) (a b : Value) : Eval Value :=
  match op, a, b with
  | .eq, .bool a, .bool b => .ok (.bool (a == b))
  | .ne, .bool a, .bool b => .ok (.bool (a != b))
  | op, .num a, .num b => .ok (.bool (match op with
      | .eq => a == b | .ne => a != b | .lt => decide (a < b)
      | .le => decide (a ≤ b) | .gt => decide (b < a) | .ge => decide (b ≤ a)))
  | _, _, _ => .error .invalid

inductive Arithmetic where
  | add | sub

def checked (op : Arithmetic) (a b : Nat) : CoreScalar.Outcome :=
  match op with
  | .add => CoreScalar.add CoreAddJs.limit a b
  | .sub => CoreScalar.sub a b

def helper (op : Arithmetic) (a b : Nat) : CoreScalar.Outcome :=
  match op with
  | .add => CoreAddJs.helper a b
  | .sub =>
    let difference : Int := (a : Int) - b
    if difference < 0 then .error .underflow else .ok difference.toNat

theorem helper_agrees (op : Arithmetic) (a b : Nat) : helper op a b = checked op a b := by
  cases op with
  | add => exact CoreAddJs.helper_agrees a b
  | sub =>
    simp only [helper, checked, CoreScalar.sub]
    split <;> split <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)

theorem subtraction_within_exact_number_range {a b : Nat}
    (ha : a < CoreAddJs.limit) (hb : b < CoreAddJs.limit) :
    -9007199254740992 < (a : Int) - b ∧ (a : Int) - b < 9007199254740992 := by
  unfold CoreAddJs.limit at ha hb
  omega

def arithmetic (perform : Arithmetic → Nat → Nat → CoreScalar.Outcome)
    (op : Arithmetic) (a b : Value) : Eval Value :=
  match a, b with
  | .num a, .num b => match perform op a b with
    | .ok value => .ok (.num value)
    | .error _ => .error .panic
  | _, _ => .error .invalid

inductive CoreExpr where
  | use (operand : Operand)
  | not (id : Nat)
  | compare (op : Compare) (left right : Operand)
  | checked (op : Arithmetic) (left right : Operand)

inductive JsExpr where
  | value (operand : Operand)
  | comparison (op : Compare) (left right : Operand)
  | helperCall (op : Arithmetic) (left right : Operand)

def lowerExpr : CoreExpr → JsExpr
  | .use operand => .value operand
  | .not id => .comparison .eq (.local id) (.literal (.bool false))
  | .compare op a b => .comparison op a b
  | .checked op a b => .helperCall op a b

def evalCore (env : Env) : CoreExpr → Eval Value
  | .use operand => read env operand
  | .not id => do return .bool (!(← readBool env id))
  | .compare op a b => do compare op (← read env a) (← read env b)
  | .checked op a b => do arithmetic checked op (← read env a) (← read env b)

def evalJs (env : Env) : JsExpr → Eval Value
  | .value operand => read env operand
  | .comparison op a b => do compare op (← read env a) (← read env b)
  | .helperCall op a b => do arithmetic helper op (← read env a) (← read env b)

theorem expression_lowering (env : Env) (expr : CoreExpr) :
    evalJs env (lowerExpr expr) = evalCore env expr := by
  cases expr with
  | use | compare => rfl
  | not id =>
    simp only [lowerExpr, evalJs, evalCore, readBool]
    cases read env (.local id) with
    | error => rfl
    | ok value => cases value with
      | num => rfl
      | bool flag => cases flag <;> rfl
  | checked op a b =>
    have agrees : helper = checked := funext fun op => funext fun a => funext fun b =>
      helper_agrees op a b
    simp [lowerExpr, evalJs, evalCore, agrees]

def execute (eval : Env → α → Eval Value) : List (Nat × α) → Env → Eval Env
  | [], env => .ok env
  | (id, expr) :: rest, env => do
    let value ← eval env expr
    execute eval rest ((id, value) :: env)

theorem instruction_order (instructions : List (Nat × CoreExpr)) (env : Env) :
    execute evalJs (instructions.map fun (id, expr) => (id, lowerExpr expr)) env =
      execute evalCore instructions env := by
  induction instructions generalizing env with
  | nil => rfl
  | cons instruction rest ih =>
    obtain ⟨id, expr⟩ := instruction
    simp only [List.map_cons, execute, expression_lowering]
    cases evalCore env expr <;> simp_all

structure Edge where
  block : Nat
  args : List Operand

inductive Exit where
  | returned (value : Value)
  | next (block : Nat) (args : List Value)

inductive Control where
  | ret (result : Operand)
  | jump (edge : Edge)
  | branch (condition : Nat) (yes no : Edge)

inductive Return where
  | value (result : Operand)
  | call (edge : Edge)
  | chooseCall (condition : Nat) (yes no : Edge)

structure Body (Expr End : Type) where
  params : List Nat
  instructions : List (Nat × Expr)
  tail : End

def lower : Body CoreExpr Control → Body JsExpr Return
  | ⟨params, instructions, tail⟩ =>
    ⟨params, instructions.map fun (id, expr) => (id, lowerExpr expr), match tail with
      | .ret value => .value value
      | .jump edge => .call edge
      | .branch condition yes no => .chooseCall condition yes no⟩

-- Arguments are read from the old environment before installing new locals.
def transfer (env : Env) (edge : Edge) : Eval Exit :=
  Exit.next edge.block <$> edge.args.mapM (read env)

def coreExit (env : Env) : Control → Eval Exit
  | .ret result => Exit.returned <$> read env result
  | .jump edge => transfer env edge
  | .branch condition yes no => do
    let flag ← readBool env condition
    transfer env (if flag then yes else no)

def jsExit (env : Env) : Return → Eval Exit
  | .value result => Exit.returned <$> read env result
  | .call edge => transfer env edge
  | .chooseCall condition yes no => do
    let flag ← readBool env condition
    if flag then transfer env yes else transfer env no

def step (eval : Env → Expr → Eval Value) (exit : Env → End → Eval Exit)
    (body : Body Expr End) (args : List Value) : Eval Exit := do
  if body.params.length != args.length then .error .invalid else
    let locals ← execute eval body.instructions (body.params.zip args)
    exit locals body.tail

theorem block_lowering (body : Body CoreExpr Control) (args : List Value) :
    step evalJs jsExit (lower body) args = step evalCore coreExit body args := by
  obtain ⟨params, instructions, tail⟩ := body
  simp only [lower, step, instruction_order]
  split
  · rfl
  · cases execute evalCore instructions (params.zip args) with
    | error => rfl
    | ok env =>
      cases tail with
      | ret | jump => rfl
      | branch condition yes no =>
        change jsExit env (.chooseCall condition yes no) = coreExit env (.branch condition yes no)
        cases h : readBool env condition with
        | error => simp [jsExit, coreExit, h] <;> rfl
        | ok flag => cases flag <;> simp [jsExit, coreExit, h] <;> rfl

def run (eval : Env → Expr → Eval Value) (exit : Env → End → Eval Exit)
    (program : List (Body Expr End)) : Nat → Nat → List Value → Eval Value
  | 0, _, _ => .error .fuel
  | fuel + 1, entry, args => do
    let some block := program[entry]? | .error .invalid
    match ← step eval exit block args with
    | .returned value => .ok value
    | .next block args => run eval exit program fuel block args

theorem program_lowering (program : List (Body CoreExpr Control))
    (fuel entry : Nat) (args : List Value) :
    run evalJs jsExit (program.map lower) fuel entry args =
      run evalCore coreExit program fuel entry args := by
  induction fuel generalizing entry args with
  | zero => rfl
  | succ fuel ih =>
    simp only [run, List.getElem?_map]
    cases program[entry]? with
    | none => rfl
    | some body =>
      simp only [Option.map_some, block_lowering]
      cases step evalCore coreExit body args with
      | error => rfl
      | ok exit => cases exit <;> simp_all

#print axioms expression_lowering
#print axioms instruction_order
#print axioms block_lowering
#print axioms program_lowering
#print axioms subtraction_within_exact_number_range

end CoreScalarJs
