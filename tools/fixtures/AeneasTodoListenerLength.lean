import TodoDom
import CoreVectorLength
import AeneasScalar

open Aeneas.Std AeneasScalar

theorem todo_listener_length_matches_core (app : TodoMvcModel.App) :
    (alloc.vec.Vec.len app.listeners).val = CoreVectorLength.length app.listeners.val :=
  alloc.vec.Vec.len_val _

theorem todo_listener_length_fits_source (app : TodoMvcModel.App) :
    CoreVectorLength.length app.listeners.val ≤ Usize.max :=
  app.listeners.slice.property

theorem todo_listener_length_matches_lowered_operation (app : TodoMvcModel.App) (layout : Nat) :
    evalVectorLength (.record layout)
      (encodeVector (.record layout) (fun listener => .record layout [.uint listener.raw]) app.listeners) =
      some (.usize (alloc.vec.Vec.len app.listeners)) :=
  evalVectorLength_encodeVector _ _ _

#print axioms todo_listener_length_matches_core
#print axioms todo_listener_length_fits_source
#print axioms todo_listener_length_matches_lowered_operation
#print axioms TodoMvcModel.unmount
