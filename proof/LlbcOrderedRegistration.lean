import Std

/- The LLBC and Core registration schedules both retain a handle only
   after the checked host attachment and its Rust result consumer succeed.
   The normalized step below includes receiver evaluation and the consumer.
   This model assumes the source checker delivered the exact steps. -/
namespace LlbcOrderedRegistration

variable {Site Host Handle Failure : Type}

def source (step : Host → Site → Host × Except Failure Handle)
    (host : Host) (handles : List Handle) :
    List Site → Host × List Handle × Option Failure
  | [] => (host, handles, none)
  | site :: rest =>
      match step host site with
      | (after, .ok h) => source step after (handles ++ [h]) rest
      | (after, .error e) => (after, handles, some e)

def lowered (step : Host → Site → Host × Except Failure Handle)
    (host : Host) (handles : Array Handle) :
    List Site → Host × List Handle × Option Failure
  | [] => (host, handles.toList, none)
  | site :: rest =>
      match step host site with
      | (after, .ok h) => lowered step after (handles.push h) rest
      | (after, .error e) => (after, handles.toList, some e)

theorem preserve_order (step : Host → Site → Host × Except Failure Handle)
    (host : Host) (handles : Array Handle) (sites : List Site) :
    lowered step host handles sites = source step host handles.toList sites := by
  induction sites generalizing host handles with
  | nil => rfl
  | cons site rest ih =>
      simp only [source, lowered]
      obtain ⟨after, outcome⟩ := step host site
      cases outcome with
      | error => rfl
      | ok h => simpa using ih after (handles.push h)

theorem failure_prefix (step : Host → Site → Host × Except Failure Handle)
    (host after : Host) (handles : Array Handle) (site : Site) (rest : List Site)
    (e : Failure) (failed : step host site = (after, .error e)) :
    lowered step host handles (site :: rest) = (after, handles.toList, some e) := by
  simp [lowered, failed]

-- The source witness limits the whole sequence and starts from Vec::new.
theorem fresh_capacity (done : List Handle) (rest : List Site)
    (admitted : done.length + 1 + rest.length ≤ 255) :
    done.length < 2^32 - 1 := by omega

end LlbcOrderedRegistration

#print axioms LlbcOrderedRegistration.preserve_order
#print axioms LlbcOrderedRegistration.failure_prefix
#print axioms LlbcOrderedRegistration.fresh_capacity
