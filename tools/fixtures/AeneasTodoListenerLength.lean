import TodoDom
import CoreVectorLength

open Aeneas.Std

theorem todo_listener_length_matches_core (app : TodoMvcModel.App) :
    (alloc.vec.Vec.len app.listeners).val = CoreVectorLength.length app.listeners.val :=
  alloc.vec.Vec.len_val _

theorem todo_listener_length_fits_source (app : TodoMvcModel.App) :
    CoreVectorLength.length app.listeners.val ≤ Usize.max :=
  app.listeners.slice.property

#print axioms todo_listener_length_matches_core
#print axioms todo_listener_length_fits_source
