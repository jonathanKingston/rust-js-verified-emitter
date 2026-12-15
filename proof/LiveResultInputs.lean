import Std

/-! Scoped public Result observations after structural validation. The
state can contain a changing receiver, other aliases and arbitrary effects.
A wildcard arm performs no payload observation. -/
namespace LiveResultInputs
abbrev Step (σ ε α : Type) := σ → Except ε α × σ

def bindStep (op : Step σ ε α) (next : α → Step σ ε β) : Step σ ε β :=
  fun s => match op s with
    | (.ok v, t) => next v t
    | (.error e, t) => (.error e, t)

def choose (isOk : Step σ ε Bool) (yes no : Step σ ε α) : Step σ ε α :=
  bindStep isOk fun ok => if ok then yes else no

theorem success (isOk : Step σ ε Bool) (read : Step σ ε α) (use : α → Step σ ε β)
    (other : Step σ ε β) (s t : σ) (tag : isOk s = (.ok true, t)) :
    choose isOk (bindStep read use) other s = bindStep read use t := by
  simp [choose, bindStep, tag]

theorem ignored_error (isOk : Step σ ε Bool) (yes : Step σ ε α)
    (fallback : α) (s t : σ) (tag : isOk s = (.ok false, t)) :
    choose isOk yes (fun u => (.ok fallback, u)) s = (.ok fallback, t) := by
  simp [choose, bindStep, tag]

theorem tag_exception (isOk : Step σ ε Bool) (yes no : Step σ ε α)
    (e : ε) (s t : σ) (stop : isOk s = (.error e, t)) :
    choose isOk yes no s = (.error e, t) := by
  simp [choose, bindStep, stop]

theorem payload_exception (isOk : Step σ ε Bool) (read : Step σ ε α) (use : α → Step σ ε β)
    (other : Step σ ε β) (e : ε) (s t u : σ)
    (tag : isOk s = (.ok true, t)) (stop : read t = (.error e, u)) :
    choose isOk (bindStep read use) other s = (.error e, u) := by
  simp [choose, bindStep, tag, stop]

-- Both pure projections agree with the original owned match when
-- observations are stable. No such assumption applies to JS proxies.
def owned (input : Except ε α) (ok : α → β) (err : ε → β) : β :=
  match input with | .ok v => ok v | .error e => err e

theorem stable (input : Except ε α) (ok : α → β) (err : ε → β)
    (tag : Step σ δ Bool) (yes no : Step σ δ β) (s : σ)
    (test : tag s = (.ok input.isOk, s))
    (left : ∀ v, input = .ok v → yes s = (.ok (ok v), s))
    (right : ∀ e, input = .error e → no s = (.ok (err e), s)) :
    choose tag yes no s = (.ok (owned input ok err), s) := by
  cases input with
  | ok v => simp [choose, bindStep, test, Except.isOk, Except.toBool, owned, left v rfl]
  | error e => simp [choose, bindStep, test, Except.isOk, Except.toBool, owned, right e rfl]

#print axioms success
#print axioms ignored_error
#print axioms tag_exception
#print axioms payload_exception
#print axioms stable
-- Distinguish a selected unit payload from the absence of an arm.
def slots (input : Except ε α) : Option α × Option ε :=
  match input with
  | .ok x => (some x, none)
  | .error e => (none, some e)

theorem unit_success : slots (Except.ok () : Except Unit Unit) = (some (), none) := by rfl
theorem unit_failure : slots (Except.error () : Except Unit Unit) = (none, some ()) := by rfl

-- Observable guards run before dispatch and both edges retain the same
-- ordered argument tuple. No purity assumption is needed on a guard.
def checked (receiver : Step σ ε Unit) (args : Step σ ε γ)
    (tag : Step σ ε Bool) (yes no : γ → Step σ ε α) : Step σ ε α :=
  bindStep receiver fun _ => bindStep args fun a => choose tag (yes a) (no a)

theorem receiver_first (receiver : Step σ ε Unit) (args : Step σ ε γ)
    (tag : Step σ ε Bool) (yes no : γ → Step σ ε α) (e : ε) (s t : σ)
    (stop : receiver s = (.error e, t)) :
    checked receiver args tag yes no s = (.error e, t) := by
  simp [checked, bindStep, stop]

theorem args_before_tag (receiver : Step σ ε Unit) (args : Step σ ε γ)
    (tag : Step σ ε Bool) (yes no : γ → Step σ ε α) (e : ε) (s t u : σ)
    (guard : receiver s = (.ok (), t)) (stop : args t = (.error e, u)) :
    checked receiver args tag yes no s = (.error e, u) := by
  simp [checked, bindStep, guard, stop]

theorem retained_arguments (receiver : Step σ ε Unit) (args : Step σ ε γ)
    (tag : Step σ ε Bool) (yes no : γ → Step σ ε α) (v : γ) (s t u : σ)
    (guard : receiver s = (.ok (), t)) (valid : args t = (.ok v, u)) :
    checked receiver args tag yes no s = choose tag (yes v) (no v) u := by
  simp [checked, bindStep, guard, valid]

#print axioms unit_success
#print axioms unit_failure
#print axioms receiver_first
#print axioms args_before_tag
#print axioms retained_arguments

-- Four guard observations on a signed field precede the independent
-- dispatch and optional body observation. Failed observations stop here.
def repeatGuard (one : Step σ ε Unit) : Nat → Step σ ε Unit
  | 0 => fun s => (.ok (), s)
  | n+1 => bindStep one fun _ => repeatGuard one n

theorem failed_guard_prefix (one : Step σ ε Unit) (n : Nat) (e : ε) (s t : σ)
    (h : one s = (.error e, t)) :
    repeatGuard one (n+1) s = (.error e, t) := by
  simp [repeatGuard, bindStep, h]

theorem guard_then_result (one : Step σ ε Unit) (tag : Step σ ε Bool)
    (left right : Step σ ε Int32) (s t : σ)
    (guard : repeatGuard one 4 s = (.ok (), t)) :
    bindStep (repeatGuard one 4) (fun _ => choose tag left right) s = choose tag left right t := by
  simp [bindStep, guard]

theorem signed_guard_trace :
    repeatGuard (ε := Unit) (fun n : Nat => (.ok (), n+1)) 4 0 = (.ok (), 4) := by rfl

#print axioms failed_guard_prefix
#print axioms guard_then_result
#print axioms signed_guard_trace
-- The kernel is invoked once. Packing has no observations of the
-- original receiver, even when its tag changed during validation.
def packAfter (f : Step σ δ (Except ε α)) : Step σ δ (Option α × Option ε) :=
  bindStep f fun v s => (.ok (slots v), s)

theorem returned_slots (f : Step σ δ (Except ε α)) (s t : σ)
    (v : Except ε α) (success : f s = (.ok v, t)) :
    packAfter f s = (.ok (slots v), t) := by
  simp [packAfter, bindStep, success]

theorem no_slots_on_throw (f : Step σ δ (Except ε α)) (s t : σ)
    (e : δ) (stop : f s = (.error e, t)) :
    packAfter f s = (.error e, t) := by
  simp [packAfter, bindStep, stop]

theorem opposite_slots (v : Except ε α) :
    slots (owned v (fun x => Except.error x) (fun e => Except.ok e)) =
      (slots v).swap := by
  cases v <;> rfl

theorem retain_false : slots (Except.ok false : Except UInt32 Bool) =
    (some false, none) := by rfl

#print axioms returned_slots
#print axioms no_slots_on_throw
#print axioms opposite_slots
#print axioms retain_false
-- A present argument may have a changing value. Run the optional read
-- only at a source binding, then construct a fresh result from its value.
def fromOption (someRead : Step σ δ α) (yes : α → Except ε β)
    (no : Except ε β) (present : Bool) : Step σ δ (Option β × Option ε) :=
  packAfter (if present then bindStep someRead (fun v s => (.ok (yes v), s))
    else fun s => (.ok no, s))

theorem absent_branch (read : Step σ δ α) (yes : α → Except ε β)
    (no : Except ε β) (s : σ) :
    fromOption read yes no false s = (.ok (slots no), s) := by rfl

theorem selected_branch (read : Step σ δ α) (yes : α → Except ε β)
    (no : Except ε β) (s t : σ) (v : α) (h : read s = (.ok v, t)) :
    fromOption read yes no true s = (.ok (slots (yes v)), t) := by
  simp [fromOption, packAfter, bindStep, h]

theorem binding_failure (read : Step σ δ α) (yes : α → Except ε β)
    (no : Except ε β) (s t : σ) (e : δ) (h : read s = (.error e, t)) :
    fromOption read yes no true s = (.error e, t) := by
  simp [fromOption, packAfter, bindStep, h]

theorem present_reads_once :
    (fromOption (δ := Unit) (fun s : Nat => (.ok s, s+1))
      Except.ok (.error false) true 3).2 = 4 := by rfl

#print axioms absent_branch
#print axioms selected_branch
#print axioms binding_failure
#print axioms present_reads_once
-- A record projection fuses the binding with its immediate field read.
-- The representation and getter implementation are separate assumptions.
def projectBound (capture : Step σ ε ρ) (field : ρ → Step σ ε α) : Step σ ε α :=
  fun s => match capture s with
    | (.error e, t) => (.error e, t)
    | (.ok row, t) => field row t

theorem adjacent_projection (capture : Step σ ε ρ) (field : ρ → Step σ ε α)
    (s : σ) : projectBound capture field s = bindStep capture field s := by
  rcases h : capture s with ⟨_ | _, t⟩ <;> simp [projectBound, bindStep, h]

theorem capture_error (capture : Step σ ε ρ) (field : ρ → Step σ ε α)
    (s t : σ) (fault : ε) (failed : capture s = (.error fault, t)) :
    projectBound capture field s = (.error fault, t) := by
  simp [projectBound, failed]

theorem moved_record :
    projectBound (ε := Unit) (fun n : Nat => (.ok n, n+1))
      (fun row s => (.ok (row, s), s)) 8 = (.ok (8, 9), 9) := by rfl

#print axioms adjacent_projection
#print axioms capture_error
#print axioms moved_record

-- Guard reads may return different enclosing records. Dispatch observes
-- the tag again. Only the selected arm captures and projects its row.
theorem signed_record_selected (one : Step σ ε Unit) (tag : Step σ ε Bool)
    (capture : Step σ ε ρ) (field : ρ → Step σ ε Int32) (other : Step σ ε Int32)
    (s t u w : σ) (row : ρ)
    (guard : repeatGuard one 4 s = (.ok (), t))
    (select : tag t = (.ok true, u)) (captured : capture u = (.ok row, w)) :
    bindStep (repeatGuard one 4)
      (fun _ => choose tag (projectBound capture field) other) s = field row w := by
  rw [guard_then_result one tag _ _ s t guard]
  simp [choose, bindStep, select, projectBound, captured]

theorem signed_field_fault (one : Step σ ε Unit) (tag : Step σ ε Bool)
    (capture : Step σ ε ρ) (field : ρ → Step σ ε Int32) (other : Step σ ε Int32)
    (s t u w : σ) (e : ε)
    (guard : repeatGuard one 4 s = (.ok (), t))
    (select : tag t = (.ok false, u)) (failed : capture u = (.error e, w)) :
    bindStep (repeatGuard one 4)
      (fun _ => choose tag other (projectBound capture field)) s = (.error e, w) := by
  rw [guard_then_result one tag _ _ s t guard]
  simp [choose, bindStep, projectBound, *]

#print axioms signed_record_selected
#print axioms signed_field_fault

-- String validation is observable even on the error path. Only success
-- runs the conversion. A conversion failure prevents packing.
def textResult (validate : Step σ δ String) (condition : Step σ δ Bool)
    (copy : String → Step σ δ String) (err : UInt32) : Step σ δ (Option String × Option UInt32) :=
  bindStep validate fun text => choose condition
    (bindStep (copy text) fun value s => (.ok (slots (.ok value)), s))
    (fun s => (.ok (slots (.error err)), s))

theorem text_result_guard (v : Step σ δ String) (b : Step σ δ Bool)
    (copy : String → Step σ δ String) (n : UInt32) (s t : σ) (e : δ)
    (failure : v s = (.error e, t)) : textResult v b copy n s = (.error e, t) := by
  simp [textResult, bindStep, failure]

theorem text_result_error (v : Step σ δ String) (b : Step σ δ Bool)
    (copy : String → Step σ δ String) (n : UInt32) (s t u : σ) (x : String)
    (valid : v s = (.ok x, t)) (no : b t = (.ok false, u)) :
    textResult v b copy n s = (.ok (none, some n), u) := by
  simp [textResult, choose, bindStep, valid, no, slots]

theorem text_result_success (v : Step σ δ String) (b : Step σ δ Bool)
    (copy : String → Step σ δ String) (n : UInt32) (s t u w : σ) (x : String)
    (valid : v s = (.ok x, t)) (yes : b t = (.ok true, u)) (moved : copy x u = (.ok x, w)) :
    textResult v b copy n s = (.ok (some x, none), w) := by
  simp [textResult, choose, bindStep, valid, yes, moved, slots]

theorem text_result_not_copied :
    textResult (δ := Unit) (fun s : Nat => (.ok "", s+1))
      (fun s => (.ok false, s+1)) (fun _ s => (.error (), s+1)) 17 0 =
        (.ok (none, some 17), 2) := by rfl

#print axioms text_result_guard
#print axioms text_result_error
#print axioms text_result_success
#print axioms text_result_not_copied

-- The only release below is the checked parent Result destructor. The
-- model assumes freeing a standard allocation has no observable effects.
-- It never applies to a user destructor or an observable cleanup.
def afterRelease (body : Step σ ε UInt32) (release : Step σ ε Unit) : Step σ ε UInt32 :=
  bindStep body fun n => bindStep release fun _ s => (.ok n, s)

theorem silent_release (body : Step σ ε UInt32) (release : Step σ ε Unit)
    (silent : ∀ s, release s = (.ok (), s)) : afterRelease body release = body := by
  funext s
  rcases h : body s with ⟨_ | _, u⟩ <;> simp [afterRelease, bindStep, h, silent]

theorem release_failure (body : Step σ ε UInt32) (release : Step σ ε Unit)
    (s t u : σ) (n : UInt32) (e : ε)
    (done : body s = (.ok n, t)) (failed : release t = (.error e, u)) :
    afterRelease body release s = (.error e, u) := by
  simp [afterRelease, bindStep, done, failed]

-- Structural validation is observable even though the text arm is a
-- wildcard. Only a fresh scalar selection can request the integer field.
def textReceiver (guard : Step σ ε Unit) (tag : Step σ ε Bool)
    (textSide : Bool) (fallback : UInt32) (read : Step σ ε UInt32) : Step σ ε UInt32 :=
  bindStep guard fun _ => bindStep tag fun b =>
    if b = textSide then (fun s => (.ok fallback, s)) else read

theorem text_wildcard (guard : Step σ ε Unit) (tag : Step σ ε Bool)
    (side : Bool) (n : UInt32) (read : Step σ ε UInt32) (s t u : σ)
    (valid : guard s = (.ok (), t)) (selected : tag t = (.ok side, u)) :
    textReceiver guard tag side n read s = (.ok n, u) := by
  simp [textReceiver, bindStep, valid, selected]

theorem text_scalar (guard : Step σ ε Unit) (tag : Step σ ε Bool)
    (side : Bool) (n : UInt32) (read : Step σ ε UInt32) (s t u : σ)
    (valid : guard s = (.ok (), t)) (selected : tag t = (.ok (!side), u)) :
    textReceiver guard tag side n read s = read u := by
  cases side <;> simp [textReceiver, bindStep, valid, selected]

theorem wildcard_trace :
    textReceiver (ε := Unit) (fun s : Nat => (.ok (), s+1))
      (fun s => (.ok true, s+1)) true 23 (fun s => (.error (), s+1)) 0 =
        (.ok 23, 2) := by rfl

#print axioms silent_release
#print axioms release_failure
#print axioms text_wildcard
#print axioms text_scalar
#print axioms wildcard_trace

-- Model a floating observation by its raw bits. No conversion, comparison
-- or zero normalization occurs on either branch. Actual JS number
-- representation is outside this model, including the choice of NaN bits.
def floatArm (receiver : Step σ ε Unit) (arg : Step σ ε UInt64)
    (selected : Step σ ε Bool) (read : Step σ ε UInt64) : Step σ ε UInt64 :=
  bindStep receiver fun _ => bindStep arg fun fallback =>
    bindStep selected fun take => if take then read else fun s => (.ok fallback, s)

theorem float_selected (v : Step σ ε Unit) (arg : Step σ ε UInt64)
    (tag : Step σ ε Bool) (read : Step σ ε UInt64) (s t u w : σ) (bits : UInt64)
    (valid : v s = (.ok (), t)) (tailArg : arg t = (.ok bits, u))
    (fresh : tag u = (.ok true, w)) : floatArm v arg tag read s = read w := by
  simp [floatArm, bindStep, valid, tailArg, fresh]

theorem float_fallback (v : Step σ ε Unit) (arg : Step σ ε UInt64)
    (tag : Step σ ε Bool) (read : Step σ ε UInt64) (s t u w : σ) (bits : UInt64)
    (valid : v s = (.ok (), t)) (tailArg : arg t = (.ok bits, u))
    (fresh : tag u = (.ok false, w)) : floatArm v arg tag read s = (.ok bits, w) := by
  simp [floatArm, bindStep, valid, tailArg, fresh]

theorem float_negative_zero :
    floatArm (ε := Unit) (fun s : Nat => (.ok (), s+1))
      (fun s => (.ok 0x8000000000000000, s+1)) (fun s => (.ok false, s+1))
      (fun s => (.error (), s+1)) 0 = (.ok 0x8000000000000000, 3) := by rfl

#print axioms float_selected
#print axioms float_fallback
#print axioms float_negative_zero
end LiveResultInputs
