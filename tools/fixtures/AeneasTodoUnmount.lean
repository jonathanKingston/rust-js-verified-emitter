import TodoDom
import BrowserBoundary
import CoreHostCall

set_option Aeneas.customDoElab false

namespace AeneasTodoUnmount
open Aeneas.Std TodoMvcModel

def unlisten : BrowserBoundary.Call := BrowserBoundary.calls[25]

theorem unlisten_binding :
    unlisten.name = "dom_unlisten" ∧ unlisten.args = [.u32] ∧ unlisten.result = .unit :=
  ⟨rfl, rfl, rfl⟩

theorem unlisten_is_not_element_remove : unlisten.name ≠ "dom_remove" := by decide

def arguments (listener : js_dom.Listener) : List BrowserBoundary.Wire :=
  [.nat listener.raw.val]

theorem arguments_valid (listener : js_dom.Listener) :
    BrowserBoundary.validArgs unlisten.args (arguments listener) = true := by
  rw [unlisten_binding.2.1]
  have bounded : listener.raw.val < 4294967296 := by scalar_tac
  simp [arguments, BrowserBoundary.validArgs, BrowserBoundary.decode, BrowserBoundary.decodeU32,
    bounded, Option.isSome]

theorem listener_forwards_exact_handle (listener : js_dom.Listener) :
    js_dom.Listener.remove listener = js_dom.dom_unlisten listener.raw := by
  rw [js_dom.Listener.remove.eq_def]

-- This describes the single live-vector shift primitive. The source Vec
-- declaration is opaque, so its agreement with this observation is a premise.
def FirstShift (before : alloc.vec.Vec α) (removed : α) (after : alloc.vec.Vec α) : Prop :=
  before.val = removed :: after.val

theorem first_shift_exact (before after : alloc.vec.Vec α) (removed : α)
    (h : FirstShift before removed after) :
    before.val.head? = some removed ∧ before.val.tail = after.val ∧
    after.val.length + 1 = before.val.length := by
  unfold FirstShift at h
  rw [h]
  simp

theorem empty_has_no_shift (before after : alloc.vec.Vec α) (removed : α)
    (empty : before.val = []) : ¬ FirstShift before removed after := by
  simp [FirstShift, empty]

theorem empty_source_step (app : App)
    (empty : ¬ 0#usize < alloc.vec.Vec.len app.listeners) :
    unmount_loop.body app = .ok (.done (app.model, app.editing, app.listeners)) := by
  rw [unmount_loop.body.eq_def]
  simp [empty]

theorem source_step_reads_unlisten_after_shift (app : App)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (listener : js_dom.Listener) (remaining : alloc.vec.Vec js_dom.Listener)
    (removed : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize =
      .ok (listener, remaining)) :
    unmount_loop.body app =
      Aeneas.Std.bind (js_dom.dom_unlisten listener.raw)
        (fun _ => .ok (.cont { app with listeners := remaining })) := by
  rw [unmount_loop.body.eq_def]
  simp [nonempty, removed, listener_forwards_exact_handle, Aeneas.Std.uncurry]

theorem source_remove_failure_skips_host (app : App) (error : Error)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (failed : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize =
      .fail error) :
    unmount_loop.body app = .fail error := by
  rw [unmount_loop.body.eq_def]
  simp [nonempty, failed]

theorem source_loop_uses_body (app : App) :
    unmount_loop app = loop unmount_loop.body app := by
  rw [unmount_loop.eq_def]

theorem source_wrapper_repackages_result (app : App) :
    unmount app =
      Aeneas.Std.bind (unmount_loop app) (Aeneas.Std.uncurry fun model =>
        Aeneas.Std.uncurry fun editing listeners =>
          .ok ({ model, editing, listeners } : App)) := by
  rw [unmount.eq_def]

abbrev RawRead (σ ε : Type) := σ → Except ε BrowserBoundary.Wire × σ
abbrev BrowserCall (σ ε : Type) :=
  σ → List BrowserBoundary.Wire → Except ε BrowserBoundary.Wire × σ

-- The external state is caller-owned. `shiftVector` commits the already
-- selected vector operation in place. The raw-field read can fail or return a
-- late untyped value, and neither that check nor the host has a rollback.
def externalStep (shiftVector : σ → σ) (readRaw : RawRead σ ε)
    (callUnlisten : BrowserCall σ ε) (initial : σ) : Except ε (Option Unit) × σ :=
  CoreHostCall.step shiftVector
    (fun shifted =>
      let (raw, observed) := readRaw shifted
      match raw with
      | .error error => (.error error, observed)
      | .ok raw =>
        if BrowserBoundary.validArgs unlisten.args [raw] then
          let (response, final) := callUnlisten observed [raw]
          (response.map (BrowserBoundary.checkResult unlisten [raw]), final)
        else (.ok none, observed))
    (fun result state => (result, state)) initial

def sourceHost (classify : ε → Error) : Except ε Unit → Result Unit
  | .ok () => .ok ()
  | .error error => .fail (classify error)

theorem ordered_step_links_source
    (app : App) (listener : js_dom.Listener) (remaining : alloc.vec.Vec js_dom.Listener)
    (shiftVector : σ → σ) (readRaw : RawRead σ ε) (callUnlisten : BrowserCall σ ε)
    (classify : ε → Error) (initial observed final : σ) (response : Except ε Unit)
    (nonempty : 0#usize < alloc.vec.Vec.len app.listeners)
    (shifted : FirstShift app.listeners listener remaining)
    (removed : TodoMvcModel.alloc.vec.Vec.remove alloc.alloc.Global app.listeners 0#usize =
      .ok (listener, remaining))
    (read : readRaw (shiftVector initial) = (.ok (.nat listener.raw.val), observed))
    (called : callUnlisten observed (arguments listener) = (response.map (fun _ => .unit), final))
    (agrees : js_dom.dom_unlisten listener.raw = sourceHost classify response) :
    app.listeners.val = listener :: remaining.val ∧
      externalStep shiftVector readRaw callUnlisten initial = (response.map some, final) ∧
      unmount_loop.body app =
        Aeneas.Std.bind (sourceHost classify response)
          (fun _ => .ok (.cont { app with listeners := remaining })) := by
  refine ⟨shifted, ?_, ?_⟩
  · have valid := arguments_valid listener
    rw [arguments] at valid called
    cases response with
    | ok value =>
      cases value
      simp [externalStep, CoreHostCall.step, read, valid, called, Except.map,
        BrowserBoundary.checkResult, BrowserBoundary.decode] ; rfl
    | error err =>
      simp [externalStep, CoreHostCall.step, read, valid, called, Except.map]
  · rw [source_step_reads_unlisten_after_shift app nonempty listener remaining removed, agrees]

theorem raw_getter_failure_keeps_shift
    (shiftVector : σ → σ) (readRaw : RawRead σ ε) (callUnlisten : BrowserCall σ ε)
    (initial after : σ) (error : ε)
    (read : readRaw (shiftVector initial) = (.error error, after)) :
    externalStep shiftVector readRaw callUnlisten initial = (.error error, after) := by
  simp [externalStep, CoreHostCall.step, read]

theorem invalid_late_handle_refuses_before_host
    (shiftVector : σ → σ) (readRaw : RawRead σ ε) (callUnlisten : BrowserCall σ ε)
    (initial after : σ)
    (read : readRaw (shiftVector initial) = (.ok (.nat 4294967296), after)) :
    externalStep shiftVector readRaw callUnlisten initial = (.ok none, after) := by
  simp [externalStep, CoreHostCall.step, read, unlisten_binding.2.1,
    BrowserBoundary.validArgs, BrowserBoundary.decode, BrowserBoundary.decodeU32, Option.isSome] ; rfl

theorem malformed_return_refuses_after_host
    (shiftVector : σ → σ) (readRaw : RawRead σ ε) (callUnlisten : BrowserCall σ ε)
    (initial observed after : σ) (listener : js_dom.Listener)
    (read : readRaw (shiftVector initial) = (.ok (.nat listener.raw.val), observed))
    (called : callUnlisten observed (arguments listener) = (.ok (.nat 0), after)) :
    externalStep shiftVector readRaw callUnlisten initial = (.ok none, after) := by
  have valid := arguments_valid listener
  rw [arguments] at valid called
  simp [externalStep, CoreHostCall.step, read, valid, called, Except.map,
    BrowserBoundary.checkResult, BrowserBoundary.decode] ; rfl

open Lean Elab Command Meta in
run_cmd
  liftTermElabM do
    let declarations : List Name := [`TodoMvcModel.alloc.vec.Vec.remove, `TodoMvcModel.js_dom.dom_unlisten]
    for declaration in declarations do
      let .axiomInfo _ ← getConstInfo declaration | throwError "expected retained opaque declaration: {declaration}"
      unless (← getUnfoldEqnFor? declaration (nonRec := true)).isNone do
        throwError "unexpected source equation for retained declaration: {declaration}"
    logInfo "Checked original Vec::remove and dom_unlisten opacity"

#print axioms unlisten_binding
#print axioms unlisten_is_not_element_remove
#print axioms listener_forwards_exact_handle
#print axioms first_shift_exact
#print axioms empty_has_no_shift
#print axioms empty_source_step
#print axioms source_step_reads_unlisten_after_shift
#print axioms source_remove_failure_skips_host
#print axioms source_loop_uses_body
#print axioms source_wrapper_repackages_result
#print axioms ordered_step_links_source
#print axioms raw_getter_failure_keeps_shift
#print axioms invalid_late_handle_refuses_before_host
#print axioms malformed_return_refuses_after_host

end AeneasTodoUnmount
