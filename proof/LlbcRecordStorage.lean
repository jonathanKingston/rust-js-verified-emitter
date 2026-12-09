import CoreStorageEffects

/- Narrow straight-line place/ordered-effect translation model only. Neither
syntax is the actual Rust LLBC/Core AST. Handle resolution and private-call
correspondence are explicit parameters; allocation, serde/planning, TypeFacts,
Rust borrow validity, JavaScript arithmetic/heap and Oxc remain open bridges. -/
namespace LlbcRecordStorage
open CoreRecordStorage

structure Place where
  binding : Nat
  field : Nat
inductive Expression where
  | literal (value : Nat)
  | read (place : Place)
  | checkedAdd (left right : Expression)
inductive CoreExpression where
  | literal (value : Nat)
  | read (handle : Handle) (field : Nat)
  | checkedAdd (left right : CoreExpression)

def checkedAdd (left right : Nat) : Action Nat Nat :=
  if left + right < 2^32 then CoreStorageEffects.pure (left + right) else CoreRecordStorage.fail .panic

def evalExpression (handles : Nat → Handle) : Expression → Action Nat Nat
  | .literal value => CoreStorageEffects.pure value
  | .read place => fun heap => (.ok (read heap (handles place.binding) place.field), heap)
  | .checkedAdd left right => CoreRecordStorage.bind (evalExpression handles left) fun a =>
      CoreRecordStorage.bind (evalExpression handles right) fun b => checkedAdd a b

def evalCoreExpression : CoreExpression → Action Nat Nat
  | .literal value => CoreStorageEffects.pure value
  | .read handle field => fun heap => (.ok (read heap handle field), heap)
  | .checkedAdd left right => CoreRecordStorage.bind (evalCoreExpression left) fun a =>
      CoreRecordStorage.bind (evalCoreExpression right) fun b => checkedAdd a b

def lowerExpression (handles : Nat → Handle) : Expression → CoreExpression
  | .literal value => .literal value
  | .read place => .read (handles place.binding) place.field
  | .checkedAdd left right => .checkedAdd (lowerExpression handles left) (lowerExpression handles right)

theorem expression_translation (handles : Nat → Handle) (expression : Expression) :
    evalCoreExpression (lowerExpression handles expression) = evalExpression handles expression := by
  induction expression with
  | literal _ => rfl
  | read _ => rfl
  | checkedAdd left right ihLeft ihRight =>
      simp only [lowerExpression, evalCoreExpression, evalExpression, ihLeft, ihRight]

inductive Program where
  | done
  | write (place : Place) (value : Expression) (next : Program)
  | call (function : Nat) (next : Program)
inductive CoreProgram where
  | done
  | write (handle : Handle) (field : Nat) (value : CoreExpression) (next : CoreProgram)
  | call (function : Nat) (next : CoreProgram)

def evalProgram (handles : Nat → Handle) (callees : Nat → Action Nat Unit) : Program → Action Nat Unit
  | .done => CoreStorageEffects.pure ()
  | .write place value next => CoreRecordStorage.bind (evalExpression handles value) fun v =>
      CoreRecordStorage.bind (write (handles place.binding) place.field v) fun _ => evalProgram handles callees next
  | .call function next => CoreRecordStorage.bind (callees function) fun _ => evalProgram handles callees next

def evalCoreProgram (callees : Nat → Action Nat Unit) : CoreProgram → Action Nat Unit
  | .done => CoreStorageEffects.pure ()
  | .write handle field value next => CoreRecordStorage.bind (evalCoreExpression value) fun v =>
      CoreRecordStorage.bind (write handle field v) fun _ => evalCoreProgram callees next
  | .call function next => CoreRecordStorage.bind (callees function) fun _ => evalCoreProgram callees next

def lowerProgram (handles : Nat → Handle) : Program → CoreProgram
  | .done => .done
  | .write place value next => .write (handles place.binding) place.field
      (lowerExpression handles value) (lowerProgram handles next)
  | .call function next => .call function (lowerProgram handles next)

theorem ordered_translation (handles : Nat → Handle)
    (sourceCallees coreCallees : Nat → Action Nat Unit)
    (calleeCorrespondence : ∀ function, coreCallees function = sourceCallees function)
    (program : Program) :
    evalCoreProgram coreCallees (lowerProgram handles program) =
      evalProgram handles sourceCallees program := by
  induction program with
  | done => rfl
  | write place value next ih =>
      simp only [lowerProgram, evalCoreProgram, evalProgram, expression_translation, ih]
  | call function next ih =>
      simp only [lowerProgram, evalCoreProgram, evalProgram, calleeCorrespondence, ih]

theorem checked_failure_skips_write (heap : Heap Nat) (handle : Handle) (field left right : Nat)
    (overflow : ¬ left + right < 2^32) :
    CoreRecordStorage.bind (checkedAdd left right) (fun value => write handle field value) heap =
      (.error .panic, heap) := by
  simp [checkedAdd, overflow, CoreRecordStorage.fail, CoreRecordStorage.bind]

-- Prior-write retention reuses CoreRecordStorage.failure_retains_prior_write.

end LlbcRecordStorage
#print axioms LlbcRecordStorage.expression_translation
#print axioms LlbcRecordStorage.ordered_translation
#print axioms LlbcRecordStorage.checked_failure_skips_write
