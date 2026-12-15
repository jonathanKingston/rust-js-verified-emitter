import Std

/- Normalized readonly writer. State can include the host trace.
   A returned domain error is distinct from a thrown exception. We assume
   checked source operands and silent generated releases. This model does
   not prove LLBC recognition, JS representations or the codec itself. -/
namespace LlbcCheckedWriter

variable {S H A D E : Type}

structure Ops (S H A D E : Type) where
  acquire : S → S × Except E (Option H)
  snapshot : S → S × Except E A
  encode : A → S → S × Except E String
  key : String
  write : H → String → String → S → S × Except E (Except D Unit)

def bindStep {X Y : Type} (step : S → S × Except E X)
    (next : X → S → S × Except E Y) (s : S) : S × Except E Y :=
  match step s with
  | (t, .error e) => (t, .error e)
  | (t, .ok x) => next x t

def source (o : Ops S H A D E) : S → S × Except E Unit :=
  bindStep o.acquire fun
    | none => fun s => (s, .ok ())
    | some h => bindStep o.snapshot fun a => bindStep (o.encode a) fun text =>
      bindStep (o.write h o.key text) fun
        | .ok () => fun s => (s, .ok ())
        | .error _ => fun s => (s, .ok ())

def blocks (o : Ops S H A D E) (s : S) : S × Except E Unit :=
  match o.acquire s with
  | (t, .error e) => (t, .error e)
  | (t, .ok none) => (t, .ok ())
  | (t, .ok (some h)) =>
    match o.snapshot t with
    | (u, .error e) => (u, .error e)
    | (u, .ok a) =>
      match o.encode a u with
      | (v, .error e) => (v, .error e)
      | (v, .ok text) =>
        match o.write h o.key text v with
        | (w, .error e) => (w, .error e)
        | (w, .ok _) => (w, .ok ())

theorem same_schedule (o : Ops S H A D E) (s : S) :
    source o s = blocks o s := by
  unfold source blocks bindStep
  generalize o.acquire s = pair
  obtain ⟨t, r⟩ := pair
  cases r with
  | error => rfl
  | ok result =>
    cases result with
    | none => rfl
    | some handle =>
      dsimp only
      cases hs : o.snapshot t with
      | mk u snap =>
        cases snap with
        | error => rfl
        | ok value =>
          dsimp only
          cases he : o.encode value u with
          | mk v encoded =>
            cases encoded with
            | error => rfl
            | ok text =>
              dsimp only
              cases hw : o.write handle o.key text v with
              | mk w result =>
                cases result with
                | error => rfl
                | ok written => cases written <;> rfl

theorem no_handle (o : Ops S H A D E) {s t : S} (missing : o.acquire s = (t, .ok none)) :
    blocks o s = (t, .ok ()) := by simp [blocks, missing]

theorem thrown_write (o : Ops S H A D E) {s t u v w : S} {h : H} {a : A} {text : String} {e : E}
    (access : o.acquire s = (t, .ok (some h))) (snapshot : o.snapshot t = (u, .ok a))
    (encoded : o.encode a u = (v, .ok text)) (failed : o.write h o.key text v = (w, .error e)) :
    blocks o s = (w, .error e) := by simp [blocks, access, snapshot, encoded, failed]

theorem returned_error (o : Ops S H A D E) {s t u v w : S} {h : H} {a : A} {text : String} {d : D}
    (access : o.acquire s = (t, .ok (some h))) (snapshot : o.snapshot t = (u, .ok a))
    (encoded : o.encode a u = (v, .ok text)) (failed : o.write h o.key text v = (w, .ok (.error d))) :
    blocks o s = (w, .ok ()) := by simp [blocks, access, snapshot, encoded, failed]

end LlbcCheckedWriter
