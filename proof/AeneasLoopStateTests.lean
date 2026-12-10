import AeneasLoopState
import LoopProofSource

/- These are explicitly handwritten test adapters against freshly extracted
Rust bodies, not generated compiler output or a source-to-Core proof. -/
set_option Aeneas.customDoElab false
namespace AeneasLoopStateTests
open Aeneas Aeneas.Std

def packRotate : U32 × U32 × U32 → List U32
  | (n, a, b) => [n, a, b]
def rotateStep : List U32 → Result (ControlFlow (List U32) U32)
  | [n, a, b] => do
      if n > 0#u32 then
        let n1 ← n - 1#u32
        .ok (.cont [n1, b, a])
      else .ok (.done a)
  | _ => .fail .undef

theorem rotate_step : ∀ state, rotateStep (packRotate state) = Aeneas.Std.bind
    ((fun (n, a, b) => LoopProof.rotate_loop.body n a b) state)
    (fun outcome => .ok (AeneasLoopState.mapState packRotate outcome)) := by
  rintro ⟨n, a, b⟩
  by_cases h : n > 0#u32
  · simp [AeneasLoopState.mapState, packRotate, rotateStep, LoopProof.rotate_loop.body, h,
      bind_tc_eq, Aeneas.Std.bind_assoc]
  · simp [AeneasLoopState.mapState, packRotate, rotateStep, LoopProof.rotate_loop.body, h]

theorem rotate_source (n a b : U32) :
    loop rotateStep [n, a, b] = LoopProof.rotate n a b := by
  simpa only [packRotate, LoopProof.rotate, LoopProof.rotate_loop] using
    AeneasLoopState.state_encoding packRotate
      (fun (n, a, b) => LoopProof.rotate_loop.body n a b) rotateStep (fun state => by simpa only using rotate_step state) (n, a, b)

def capturedStep (value : U32) : List U32 → Result (ControlFlow (List U32) Unit)
  | [n] => do
      if n > 0#u32 then
        let _unused ← value + 1#u32
        let n1 ← n - 1#u32
        .ok (.cont [n1])
      else .ok (.done ())
  | _ => .fail .undef

theorem captured_step (value : U32) : ∀ n, capturedStep value [n] = Aeneas.Std.bind
    (LoopProof.captured_loop.body value n)
    (fun outcome => .ok (AeneasLoopState.mapState (fun n => [n]) outcome)) := by
  intro n
  by_cases h : n > 0#u32
  · simp [AeneasLoopState.mapState, capturedStep, LoopProof.captured_loop.body, h,
      bind_tc_eq, Aeneas.Std.bind_assoc]
  · simp [AeneasLoopState.mapState, capturedStep, LoopProof.captured_loop.body, h]

theorem captured_source (n value : U32) :
    loop (capturedStep value) [n] = LoopProof.captured n value := by
  simpa only [LoopProof.captured, LoopProof.captured_loop] using
    AeneasLoopState.state_encoding (fun n => [n])
      (LoopProof.captured_loop.body value) (capturedStep value) (fun state => by simpa only using captured_step value state) n

-- Invalid target states are outside the encoding image; they are not arbitrary
-- foreign values silently admitted by this proof.
theorem invalid_state : rotateStep [] = .fail .undef := rfl

#print axioms rotate_step
#print axioms rotate_source
#print axioms captured_step
#print axioms captured_source
#print axioms invalid_state
end AeneasLoopStateTests
