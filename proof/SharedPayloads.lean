/-!
The private tagged-record encoding and the two result edges, over immutable
values. These equations model the new lowering. They do not connect Charon
decoding, Rust implementation, emitted bytes or the JS engine to Lean.
-/
namespace SharedPayloads

/-- One entry per declared variant. Each entry carries a whole ordered
    product. The source checker validates the product type for its arm. -/
def slots (tag count : Nat) (fields : List α) : List (Option (List α)) :=
  match count, tag with
  | 0, _ => []
  | n+1, 0 => some fields :: List.replicate n none
  | n+1, k+1 => none :: slots k n fields

/-- A chain of Core MatchOptionalRecord edges. No fallthrough payload. -/
def select (arms : List (Option (List α))) : Option (Nat × List α) :=
  match arms with
  | [] => none
  | some fields :: _ => some (0, fields)
  | none :: tail => (select tail).map fun (i, fields) => (i+1, fields)

theorem matched (tag count : Nat) (fields : List α) (valid : tag < count) :
    select (slots tag count fields) = some (tag, fields) := by
  induction count generalizing tag with
  | zero => exact (Nat.not_lt_zero _ valid).elim
  | succ n ih =>
    cases tag with
    | zero => rfl
    | succ k => simp [slots, select, ih k (Nat.lt_of_succ_lt_succ valid)]

theorem badTag (tag count : Nat) (fields : List α) (invalid : count ≤ tag) :
    select (slots tag count fields) = none := by
  induction count generalizing tag with
  | zero => cases tag <;> rfl
  | succ n ih =>
    cases tag with
    | zero => exact (Nat.not_succ_le_zero _ invalid).elim
    | succ k => simp [slots, select, ih k (Nat.le_of_succ_le_succ invalid)]

def project (arms : List (Option (List α))) (tag field : Nat) : Option α := do
  let (actual, fields) ← select arms
  if actual = tag then fields[field]? else none

theorem orderedField (tag n i : Nat) (fields : List α) (valid : tag < n) :
    project (slots tag n fields) tag i = fields[i]? := by
  simp [project, matched tag n fields valid]

theorem wrongArm (tag n other i : Nat) (fields : List α)
    (valid : tag < n) (different : tag ≠ other) :
    project (slots tag n fields) other i = none := by
  simp [project, matched tag n fields valid, different]

/-- Unlike a private Result edge, the record crossing the public adapter
    contains two typed optional slots. -/
def pack : Except E A → Option A × Option E
  | .ok x => (some x, none)
  | .error e => (none, some e)

def unpack : Option A × Option E → Option (Except E A)
  | (some x, none) => some (.ok x)
  | (none, some e) => some (.error e)
  | _ => none

theorem packed (r : Except E A) : unpack (pack r) = some r := by
  cases r <;> rfl

theorem ambiguous (x : A) (e : E) : unpack (some x, some e) = none := rfl

/-- Outer failure is a panic. A residual is only the Err with its error,
    since its success type is empty. -/
abbrev Run (P E A : Type) := Except P (Except E A)

def branch : Except E A → Sum A (Except E Empty)
  | .ok a => .inl a
  | .error e => .inr (.error e)

def sourceTry (r : Run P E A) (convert : E → Except P F)
    (rest : A → Run P F B) : Except P (Except F B) := do
  match branch (← r) with
  | .inl a => rest a
  | .inr (.error e) => return .error (← convert e)
  | .inr (.ok impossible) => nomatch impossible

def resultEdges (r : Run P E A) (convert : E → Except P F)
    (rest : A → Run P F B) : Run P F B :=
  match r with
  | .error p => .error p
  | .ok (.ok a) => rest a
  | .ok (.error e) =>
    match convert e with
    | .ok f => .ok (.error f)
    | .error p => .error p

theorem question (r : Run P E A) (convert : E → Except P F)
    (rest : A → Run P F B) :
    sourceTry r convert rest = resultEdges r convert rest := by
  cases r with
  | error => rfl
  | ok x =>
    cases x with
    | ok => rfl
    | error e => cases h : convert e <;> simp [sourceTry, branch, resultEdges, h, Bind.bind, Except.bind] <;> rfl

theorem conversionPanic (convert : E → Except P F) (e : E) (p : P)
    (raises : convert e = .error p) (rest : A → Run P F B) :
    resultEdges (.ok (.error e)) convert rest = .error p := by
  simp [resultEdges, raises]

/-- Run the conversion body, then select the actual success discriminant.
    Neither the input number nor a failed conversion determines that tag. -/
def classify (body : Nat → Run P Unit Nat) (arm : Nat → B)
    (reject : B) (input : Nat) : Except P B :=
  match body input with
  | .error p => .error p
  | .ok (.error _) => .ok reject
  | .ok (.ok tag) => .ok (arm tag)

theorem remapped (body : Nat → Run P Unit Nat) (arm : Nat → B) (reject : B)
    (input tag : Nat) (returns : body input = .ok (.ok tag)) :
    classify body arm reject input = .ok (arm tag) := by
  simp [classify, returns]

theorem rejectedPanic (body : Nat → Run P Unit Nat) (arm : Nat → B) (reject : B)
    (input : Nat) (p : P) (raises : body input = .error p) :
    classify body arm reject input = .error p := by
  simp [classify, raises]

#print axioms matched
#print axioms badTag
#print axioms orderedField
#print axioms wrongArm
#print axioms packed
#print axioms ambiguous
#print axioms question
#print axioms conversionPanic
#print axioms remapped
#print axioms rejectedPanic

end SharedPayloads
