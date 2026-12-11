import AeneasMountFirstRender

set_option Aeneas.customDoElab false

open Aeneas Aeneas.Std AeneasScalar TodoMvcModel AeneasCallsArtifact

theorem forged_uses_before_route (resolve : CallResolver) (saved : Value) (before routed : todo.Model) :
    evalCalls resolve [] [saved, encodeRecord1 before, encodeRecord1 routed, .unit ()]
      mountFirstRenderApply =
      resolve "TodoMvcModel.apply"
        [encodeRecord0 ⟨before, none, alloc.vec.Vec.new js_dom.Listener⟩, .boolean false] := by
  exact frozen_mount_first_render_arguments resolve saved before routed

theorem forged_saves_at_first_render (resolve : CallResolver) (saved : Value) (before routed : todo.Model) :
    evalCalls resolve [] [saved, encodeRecord1 before, encodeRecord1 routed, .unit ()]
      mountFirstRenderApply =
      resolve "TodoMvcModel.apply"
        [encodeRecord0 ⟨routed, none, alloc.vec.Vec.new js_dom.Listener⟩, .boolean true] := by
  exact frozen_mount_first_render_arguments resolve saved before routed
