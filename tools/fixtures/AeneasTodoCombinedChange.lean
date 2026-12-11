import AeneasTodoChangeSetAll

set_option Aeneas.customDoElab false

namespace AeneasTodoCombinedChange
open Aeneas Aeneas.Std

open TodoMvcModel in
theorem original_individual_change (app : App) (raw : U32)
    (allMiss : js_dom.Event.closest { raw } (toStr ".toggle-all") = .ok none)
    (oneHit : «matches» { raw } (toStr ".toggle") = .ok true) :
    on_event app 1#u32 raw =
      Std.bind (target_id { raw }) (fun target =>
        Std.bind
          (match target with
           | none => .ok (app, false)
           | some id => Std.bind (todo.toggle app.model id)
               (uncurry fun changed model => .ok ({ app with model }, changed)))
          (uncurry fun updated changed => Std.bind (apply updated changed) fun _ => .ok updated)) := by
  rw [← AeneasTodoChangeSetAll.change_tag, AeneasTodoEventPrefix.known_keeps_exact_event_handle]
  change change app { raw := raw } = _
  rw [change.eq_def]
  simp only [allMiss, bind_ok, oneHit, ite_true]
  rfl

#print axioms original_individual_change

end AeneasTodoCombinedChange
