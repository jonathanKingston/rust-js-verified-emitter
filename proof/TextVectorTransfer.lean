import Std

/-! Scoped boundary model. Each observation includes one loop test
and, only if it succeeds, one item validation. The reader supplies the
effects and either a stop, another admitted element or the actual error.
The list in the comparison model is an erased validation history. -/
namespace TextVectorTransfer

abbrev Read (σ ε : Type) := Nat → σ → Except ε (Option String) × σ

def run (read : Read σ ε) (a : ρ) (i : Nat) (s : σ) :
    Nat → Option (Except ε ρ × σ)
  | 0 => none
  | n+1 => match read i s with
    | (.error e,t) => some (.error e,t)
    | (.ok none,t) => some (.ok a,t)
    | (.ok (some _),t) => run read a (i+1) t n

def history (read : Read σ ε) (a : ρ) (i : Nat) (s : σ) (seen : List String) :
    Nat → Option (Except ε ρ × σ)
  | 0 => none
  | n+1 => match read i s with
    | (.error e,t) => some (.error e,t)
    | (.ok none,t) => some (.ok a,t)
    | (.ok (some x),t) => history read a (i+1) t (x :: seen) n

theorem erase_history (read : Read σ ε) (a : ρ) (i : Nat) (s : σ)
    (seen : List String) (n : Nat) :
    history read a i s seen n = run read a i s n := by
  induction n generalizing i s seen with
  | zero => rfl
  | succ n ih =>
    simp only [history, run]
    cases read i s with
    | mk status t =>
      cases status with
      | error => rfl
      | ok item =>
        cases item with
        | none => rfl
        | some x => exact ih (i+1) t (x :: seen)

theorem original_receiver (read : Read σ ε) (a b : ρ) (i : Nat) (s t : σ) (n : Nat)
    (done : run read a i s n = some (.ok b,t)) : b = a := by
  induction n generalizing i s with
  | zero => simp [run] at done
  | succ n ih =>
    cases h : read i s with
    | mk result u =>
      cases result with
      | error => simp [run,h] at done
      | ok item =>
        cases item with
        | none =>
          simp [run,h] at done
          exact done.1.symm
        | some x =>
          simp [run,h] at done
          exact ih (i+1) u done

theorem exception_prefix :
    run (fun i (s : Nat) => if i = 0 then (.ok (some "a"),s+1) else (.error 9,s+2))
      7 0 0 4 = some (.error 9,3) := by rfl

theorem changing_length :
    run (ε:=Unit) (fun _ (s : Nat) => if s = 0 then (.ok (some ""),1) else (.ok none,2))
      7 0 0 4 = some (.ok 7,2) := by rfl

#print axioms erase_history
#print axioms original_receiver
#print axioms exception_prefix
#print axioms changing_length
end TextVectorTransfer
